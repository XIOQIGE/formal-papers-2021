module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "Defensive
   Alliances in Graphs", arXiv:2111.05545, https://arxiv.org/abs/2111.05545, DOI:
   https://doi.org/10.1016/j.tcs.2022.06.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.ParameterizedComplexity.MultidimSubsetSum
public import Papers.arxiv_2111_05545.Defs


/-!
# Section 2: Parameterized `W[1]`-Hardness of `Defensive Alliance`

Formalizes Section 2 (``, `October2021DA.tex`, L233–846) of Ajinkya Gaikwad
and Soumen Maity, *"Defensive Alliances in Graphs"* (`arXiv:2111.05545`), proving under standard
Lean axioms:

* Problem boxes **`Multidimensional Subset Sum (MSS)`** (``, L240–247) and
  **`Multidimensional Relaxed Subset Sum (MRSS)`** (``, L261–268), together with the
  cited `W[1]`-hardness of `MRSS` parameterized by `k + k'` even under unary integer encoding
  (L270–271, proved under standard Lean axioms in
  `PaperLib.Computability.ParameterizedComplexity.MultidimSubsetSum`).
* **Theorem 1** (``, L277–280): `Defensive Alliance` is `W[1]`-hard when parameterized
  by the size of a vertex deletion set into trees of height at most `2`, even when restricted to
  bipartite graphs (`theorem1_bipartite_w1Hard_treeHeightTwoDeletion`,
  `theorem1_w1Hard_treeHeightTwoDeletion`), via the verbatim polynomial-time FPT reduction
  `unaryMRSSToBipartiteDA` whose output graph has bipartition `(V₁, V₂)` (L703) and height-`≤ 1`
  star-forest deletion set `D = U ∪ F ∪ H^□ ∪ V_a^□ ∪ {h^0_p : p ∈ P} ∪ {t, t'}` of size
  `3 k + 16 ≤ 3 (k + k') + 16` (L702).
* **Theorem 2** (L834–846): `Defensive Alliance` is `W[1]`-hard when parameterized by any of
  feedback vertex set number (`fvs`), treewidth (`tw`), clique-width (`cw`), pathwidth (`pw`), or
  treedepth (`td`), both on bipartite graphs and on general graphs.
-/

public section

namespace Papers.arxiv_2111_05545

open PaperLib PaperLib.SimpleGraph PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Section 2 problem boxes `MSS` (``) and `MRSS` (``) -/

/-- Instance `(k, S, t)` of **`Multidimensional Subset Sum (MSS)`**
(`October2021DA.tex`, ``, L240–247). -/
abbrev MSSInstance : Type := PaperLib.Computability.MSSInstance

/-- Language **`Multidimensional Subset Sum (MSS)`** (`October2021DA.tex`, ``,
L240–247): given `k`, `S = {s_1, …, s_n} ⊆ ℕ^k`, and `t ∈ ℕ^k`, decide whether there exists
`S' ⊆ S` with `∑_{s ∈ S'} s = t`. -/
abbrev MSS : Set MSSInstance := PaperLib.Computability.MSS

/-- Parameter `k` (`dim`) of `Multidimensional Subset Sum` (`L245`). -/
abbrev mssParam (I : MSSInstance) : ℕ := I.dim

/-- Instance `(k, k', S, t)` of **`Multidimensional Relaxed Subset Sum (MRSS)`**
(`October2021DA.tex`, ``, L261–268). -/
abbrev MRSSInstance : Type := PaperLib.Computability.MRSSInstance

/-- Language **`Multidimensional Relaxed Subset Sum (MRSS)`** (`October2021DA.tex`, ``,
L261–268): given `k`, `S = {s_1, …, s_n} ⊆ ℕ^k`, `t ∈ ℕ^k`, and `k'`, decide whether there exists
`S' ⊆ S` with `|S'| ≤ k'` and `∑_{s ∈ S'} s ≥ t` coordinatewise. -/
abbrev MRSS : Set MRSSInstance := PaperLib.Computability.MRSS

/-- Combined parameter `k + k'` of `MRSS` (`L266`). -/
abbrev mrssParam (I : MRSSInstance) : ℕ := I.param

/-- `MRSS` is `W[1]`-hard parameterized by `k + k'` even when all input integers are encoded in
unary (`October2021DA.tex`, L270–271; Ganian–Klute–Ordyniak 2020). -/
theorem unaryMRSS_w1Hard : WHard 1 encUnaryMRSS mrssParam MRSS :=
  PaperLib.Computability.unaryMRSS_wHard

/-- `MRSS` is `W[1]`-hard parameterized by `k + k'` under binary integer encoding. -/
theorem mrss_w1Hard : WHard 1 encMRSS mrssParam MRSS :=
  PaperLib.Computability.mrss_wHard

/-! ### 2. Typed Section 2 bipartite gadget graph (`October2021DA.tex`, L656–828) -/

/-- Maximum coordinate `max(s)` of a list of natural numbers (computable without `foldl`). -/
@[expose] def listMaxNat (l : List ℕ) : ℕ :=
  (l.filter fun x ↦ l.all fun y ↦ decide (y ≤ x)).headD 0

private lemma listMaxNat_le_iff {l : List ℕ} {b : ℕ} :
    listMaxNat l ≤ b ↔ ∀ y ∈ l, y ≤ b := by
  unfold listMaxNat
  by_cases hemp : l = []
  · subst hemp; simp
  · have hex : ∃ m ∈ l, ∀ y ∈ l, y ≤ m := by
      induction l with
      | nil => contradiction
      | cons a tl ih =>
          rcases tl with _ | ⟨c, tl'⟩
          · exact ⟨a, by simp, fun y hy ↦ by simp at hy; omega⟩
          · obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil c tl')
            by_cases ham : m ≤ a
            · refine ⟨a, by simp, fun y hy ↦ ?_⟩
              rcases List.mem_cons.mp hy with rfl | hyt
              · exact le_rfl
              · exact (hle y hyt).trans ham
            · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy ↦ ?_⟩
              rcases List.mem_cons.mp hy with rfl | hyt
              · omega
              · exact hle y hyt
    obtain ⟨m, hml, hmax⟩ := hex
    have hmem : m ∈ l.filter (fun x ↦ l.all fun y ↦ decide (y ≤ x)) := by
      simp only [List.mem_filter, List.all_eq_true, decide_eq_true_eq]
      exact ⟨hml, hmax⟩
    have hall_eq : ∀ x ∈ l.filter (fun x ↦ l.all fun y ↦ decide (y ≤ x)), x = m := by
      intro x hx
      simp only [List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hx
      exact le_antisymm (hmax x hx.1) (hx.2 m hml)
    cases hf : l.filter (fun x ↦ l.all fun y ↦ decide (y ≤ x)) with
    | nil => simp [hf] at hmem
    | cons a tl =>
        have ha : a = m := hall_eq a (by simp [hf])
        simp only [List.headD_cons, ha]
        exact ⟨fun hmb y hy ↦ (hmax y hy).trans hmb, fun h ↦ h m hml⟩

/-- Every element of `l` is bounded above by `listMaxNat l`. -/
lemma le_listMaxNat_of_mem {l : List ℕ} {y : ℕ} (hy : y ∈ l) :
    y ≤ listMaxNat l :=
  (listMaxNat_le_iff.mp le_rfl) y hy

private lemma listMaxNat_pos_of_exists_pos {l : List ℕ} {y : ℕ} (hy : y ∈ l) (hpos : 0 < y) :
    1 ≤ listMaxNat l :=
  Nat.succ_le_of_lt (lt_of_lt_of_le hpos (le_listMaxNat_of_mem hy))

/-- Maximum coordinate `max(s)` of `vec s : Fin k → ℕ`. -/
@[expose] def sec2VecMax {k n : ℕ} (vec : Fin n → Fin k → ℕ) (s : Fin n) : ℕ :=
  listMaxNat ((List.range k).map fun i ↦ if h : i < k then vec s ⟨i, h⟩ else 0)

/-- Every coordinate `vec s i` is bounded above by `sec2VecMax vec s`. -/
lemma le_sec2VecMax {k n : ℕ} (vec : Fin n → Fin k → ℕ) (s : Fin n) (i : Fin k) :
    vec s i ≤ sec2VecMax vec s := by
  refine le_listMaxNat_of_mem ?_
  rw [List.mem_map]
  exact ⟨i.1, List.mem_range.mpr i.2, by simp [i.2]⟩

/-- Star leaf count `|A_s| = |B_s| = max(s) + 1` (`L678–679`). -/
@[expose] def sec2StarSize {k n : ℕ} (vec : Fin n → Fin k → ℕ) (s : Fin n) : ℕ :=
  sec2VecMax vec s + 1

/-- Total star half-size `M = ∑_{s ∈ S} (max(s) + 1)`. -/
@[expose] def sec2TotalM {k n : ℕ} (vec : Fin n → Fin k → ℕ) : ℕ :=
  ∑ s : Fin n, sec2StarSize vec s

/-- Ring block size `N = ∑_{s ∈ S} (2 max(s) + 2) = 2 M` (`L657`). -/
@[expose] def sec2BigN {k n : ℕ} (vec : Fin n → Fin k → ℕ) : ℕ :=
  2 * sec2TotalM vec

/-- Total coordinate sum `Σ_i = ∑_{s ∈ S} s(i)`. -/
@[expose] def sec2CoordSum {k n : ℕ} (vec : Fin n → Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ s : Fin n, vec s i

/-- Square-neighbor count `|V_{u_i}^□| = 2 N + 2 t(i) - ∑_{s ∈ S} s(i)` (`L659`). -/
@[expose] def sec2VuSize {k n : ℕ} (vec : Fin n → Fin k → ℕ) (tgt : Fin k → ℕ) (i : Fin k) : ℕ :=
  2 * sec2BigN vec + 2 * tgt i - sec2CoordSum vec i

/-- Number `|N_U(a^s_j)|` of coordinates `i < k` with `j < s(i)` (`L688`). -/
@[expose] def sec2ADegU {k n : ℕ} (vec : Fin n → Fin k → ℕ) (s : Fin n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ j < vec s i).card

/-- Alliance size budget `r = (k + 3) N + 2 k + 6 + M + k'` (`L698`). -/
@[expose] def sec2BudgetR (k kp : ℕ) {n : ℕ} (vec : Fin n → Fin k → ℕ) : ℕ :=
  (k + 3) * sec2BigN vec + 2 * k + 6 + sec2TotalM vec + kp

/-- Guard-set cardinality `|V_x| = 2 r + 2` (`L700`). -/
@[expose] def sec2GuardSize (k kp : ℕ) {n : ℕ} (vec : Fin n → Fin k → ℕ) : ℕ :=
  2 * sec2BudgetR k kp vec + 2

private lemma sec2CoordSum_lt_totalM {k n : ℕ} (hn : 1 ≤ n) (vec : Fin n → Fin k → ℕ)
    (i : Fin k) : sec2CoordSum vec i < sec2TotalM vec := by
  have hlt : ∀ s : Fin n, vec s i < sec2StarSize vec s := fun s ↦
    Nat.lt_succ_of_le (le_sec2VecMax vec s i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_lt_sum (fun s _ ↦ (hlt s).le) ⟨⟨0, hn⟩, Finset.mem_univ _, hlt ⟨0, hn⟩⟩

/-- Square vertices on side `V₁` (`H^□ ∪ V_a^□`, hooked to `t'`, `L701–703`). -/
inductive Sec2Sq1 (k : ℕ) : Type
  | hSq (j : Fin 3)
  | vaSq (j : Fin (k + 5))
  deriving DecidableEq

/-- Finite enumeration of `Sec2Sq1 k`. -/
instance instFintypeSec2Sq1 (k : ℕ) : Fintype (Sec2Sq1 k) :=
  Fintype.ofEquiv (Fin 3 ⊕ Fin (k + 5))
    { toFun := fun | .inl j => .hSq j | .inr j => .vaSq j
      invFun := fun | .hSq j => .inl j | .vaSq j => .inr j
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Square vertices on side `V₂` (`⋃_p V_p^□ ∪ ⋃_u V_u^□ ∪ ⋃_f V_f^□`, hooked to `t`). -/
inductive Sec2Sq2 {k n : ℕ} (vec : Fin n → Fin k → ℕ) (tgt : Fin k → ℕ) : Type
  | vpSq (p : Fin (k + 3)) (j : Fin (sec2BigN vec))
  | vuSq (i : Fin k) (j : Fin (sec2VuSize vec tgt i))
  | vfSq (f : Fin 3) (j : Fin (2 * sec2BigN vec))
  deriving DecidableEq

/-- Finite enumeration of `Sec2Sq2 vec tgt`. -/
instance instFintypeSec2Sq2 {k n : ℕ} (vec : Fin n → Fin k → ℕ) (tgt : Fin k → ℕ) :
    Fintype (Sec2Sq2 vec tgt) :=
  Fintype.ofEquiv
    ((Fin (k + 3) × Fin (sec2BigN vec)) ⊕
     ((i : Fin k) × Fin (sec2VuSize vec tgt i)) ⊕
     (Fin 3 × Fin (2 * sec2BigN vec)))
    { toFun := fun
        | .inl pj => .vpSq pj.1 pj.2
        | .inr (.inl ij) => .vuSq ij.1 ij.2
        | .inr (.inr fj) => .vfSq fj.1 fj.2
      invFun := fun
        | .vpSq p j => .inl (p, j)
        | .vuSq i j => .inr (.inl ⟨i, j⟩)
        | .vfSq f j => .inr (.inr (f, j))
      left_inv := fun z ↦ by rcases z with ⟨p, j⟩ | ⟨i, j⟩ | ⟨f, j⟩ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Vertex set of the Section 2 bipartite graph `G` (`L656–703`). `ring p` represents `u_p ∈ U`
for `p < k` and `f_{p - k} ∈ F` for `k ≤ p < k + 3`. -/
inductive Sec2Vert {k n : ℕ} (kp : ℕ) (vec : Fin n → Fin k → ℕ) (tgt : Fin k → ℕ) : Type
  | ring (p : Fin (k + 3))
  | h0 (p : Fin (k + 3))
  | hp (p : Fin (k + 3)) (j : Fin (sec2BigN vec))
  | xs (s : Fin n)
  | ys (s : Fin n)
  | as (s : Fin n) (j : Fin (sec2StarSize vec s))
  | bs (s : Fin n) (j : Fin (sec2StarSize vec s))
  | sq1 (x : Sec2Sq1 k)
  | sq2 (x : Sec2Sq2 vec tgt)
  | guard1 (x : Sec2Sq1 k) (g : Fin (sec2GuardSize k kp vec))
  | guard2 (x : Sec2Sq2 vec tgt) (g : Fin (sec2GuardSize k kp vec))
  | vt
  | vt'
  deriving DecidableEq

/-- Finite enumeration of `Sec2Vert kp vec tgt`. -/
instance instFintypeSec2Vert {k n : ℕ} (kp : ℕ) (vec : Fin n → Fin k → ℕ)
    (tgt : Fin k → ℕ) : Fintype (Sec2Vert kp vec tgt) := by
  let S :=
    Fin (k + 3) ⊕ Fin (k + 3) ⊕ (Fin (k + 3) × Fin (sec2BigN vec)) ⊕
    Fin n ⊕ Fin n ⊕ ((s : Fin n) × Fin (sec2StarSize vec s)) ⊕
    ((s : Fin n) × Fin (sec2StarSize vec s)) ⊕
    Sec2Sq1 k ⊕ Sec2Sq2 vec tgt ⊕
    (Sec2Sq1 k × Fin (sec2GuardSize k kp vec)) ⊕
    (Sec2Sq2 vec tgt × Fin (sec2GuardSize k kp vec)) ⊕ Bool
  exact Fintype.ofEquiv S
    { toFun := fun
        | .inl p => .ring p
        | .inr (.inl p) => .h0 p
        | .inr (.inr (.inl pj)) => .hp pj.1 pj.2
        | .inr (.inr (.inr (.inl s))) => .xs s
        | .inr (.inr (.inr (.inr (.inl s)))) => .ys s
        | .inr (.inr (.inr (.inr (.inr (.inl sj))))) => .as sj.1 sj.2
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl sj)))))) => .bs sj.1 sj.2
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => .sq1 x
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => .sq2 x
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl xg))))))))) =>
            .guard1 xg.1 xg.2
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl xg)))))))))) =>
            .guard2 xg.1 xg.2
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr false)))))))))) => .vt
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr true)))))))))) => .vt'
      invFun := fun
        | .ring p => .inl p
        | .h0 p => .inr (.inl p)
        | .hp p j => .inr (.inr (.inl (p, j)))
        | .xs s => .inr (.inr (.inr (.inl s)))
        | .ys s => .inr (.inr (.inr (.inr (.inl s))))
        | .as s j => .inr (.inr (.inr (.inr (.inr (.inl ⟨s, j⟩)))))
        | .bs s j => .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, j⟩))))))
        | .sq1 x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))
        | .sq2 x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))
        | .guard1 x g =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x, g))))))))))
        | .guard2 x g =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x, g)))))))))))
        | .vt =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr false))))))))))
        | .vt' =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr true))))))))))
      left_inv := fun z ↦ by
        rcases z with p | p | ⟨p, j⟩ | s | s | ⟨s, j⟩ | ⟨s, j⟩ | x | x |
          ⟨x, g⟩ | ⟨x, g⟩ | (_ | _) <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }

/-- Bipartition coloring `(V₁, V₂)` of `October2021DA.tex` L703 (`true` = `V₁`, `false` = `V₂`). -/
private def sec2Col {k n kp : ℕ} {vec : Fin n → Fin k → ℕ} {tgt : Fin k → ℕ} :
    Sec2Vert kp vec tgt → Bool
  | .ring _ | .h0 _ | .xs _ | .ys _ | .sq1 _ | .guard2 _ _ | .vt' => true
  | .hp _ _ | .as _ _ | .bs _ _ | .sq2 _ | .guard1 _ _ | .vt => false

/-- Directed `V₁ → V₂` edge relation of the Section 2 gadget graph `G` (`L658–701`). -/
@[expose] def sec2DirAdj {k n kp : ℕ} (vec : Fin n → Fin k → ℕ) (tgt : Fin k → ℕ) :
    Sec2Vert kp vec tgt → Sec2Vert kp vec tgt → Bool
  | .ring p, .hp q _ => decide (p.1 = q.1 ∨ p.1 = (q.1 + 1) % (k + 3))
  | .ring p, .sq2 (.vuSq i _) => decide (p.1 = i.1)
  | .ring p, .sq2 (.vfSq f _) => decide (p.1 = k + f.1)
  | .ring p, .as s j =>
      if h : p.1 < k then decide (j.1 < vec s ⟨p.1, h⟩) else true
  | .ring p, .bs _ _ => decide (k ≤ p.1)
  | .h0 p, .hp q _ => decide (p = q)
  | .h0 p, .sq2 (.vpSq q _) => decide (p = q)
  | .sq1 (.hSq _), .hp _ _ => true
  | .sq1 (.vaSq l), .as s j => decide (l.1 < sec2ADegU vec s j.1 + 5)
  | .xs s, .as s' _ => decide (s = s')
  | .ys s, .bs s' _ => decide (s = s')
  | .sq1 x, .guard1 x' _ => decide (x = x')
  | .vt', .guard1 _ _ => true
  | .guard2 x _, .sq2 x' => decide (x = x')
  | .guard2 _ _, .vt => true
  | _, _ => false

private lemma sec2DirAdj_col {k n kp : ℕ} {vec : Fin n → Fin k → ℕ} {tgt : Fin k → ℕ}
    {u v : Sec2Vert kp vec tgt} (h : sec2DirAdj vec tgt u v = true) :
    sec2Col u = true ∧ sec2Col v = false := by
  cases u <;> cases v <;> simp only [sec2Col, and_self] <;> simp [sec2DirAdj] at h

/-- Typed simple graph `G` of the Section 2 reduction. -/
@[expose] def sec2SimpleGraph {k n : ℕ} (kp : ℕ) (vec : Fin n → Fin k → ℕ) (tgt : Fin k → ℕ) :
    SimpleGraph (Sec2Vert kp vec tgt) where
  Adj u v := sec2DirAdj vec tgt u v = true ∨ sec2DirAdj vec tgt v u = true
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with h | h <;> have ⟨h1, h2⟩ := sec2DirAdj_col h <;> rw [h1] at h2 <;> cases h2⟩

/-- Decidable adjacency relation on `sec2SimpleGraph kp vec tgt`. -/
instance instDecidableRelSec2Adj {k n kp : ℕ} (vec : Fin n → Fin k → ℕ)
    (tgt : Fin k → ℕ) : DecidableRel (sec2SimpleGraph kp vec tgt).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (sec2DirAdj vec tgt u v = true ∨ _))

/-- `sec2SimpleGraph` is bipartite with bipartition `(V₁, V₂)` (`L703`). -/
lemma sec2SimpleGraph_isBipartite {k n kp : ℕ} (vec : Fin n → Fin k → ℕ)
    (tgt : Fin k → ℕ) : (sec2SimpleGraph kp vec tgt).IsBipartite :=
  isBipartite_of_boolColoring sec2Col fun _ _ hadj ↦ by
    rcases hadj with h | h
    · obtain ⟨h1, h2⟩ := sec2DirAdj_col h; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := sec2DirAdj_col h; simp [h1, h2]

/-- Deletion set predicate `D = U ∪ F ∪ H^□ ∪ V_a^□ ∪ {h^0_p : p ∈ P} ∪ {t, t'}` (`L702`). -/
private def sec2InDel {k n kp : ℕ} {vec : Fin n → Fin k → ℕ} {tgt : Fin k → ℕ} :
    Sec2Vert kp vec tgt → Bool
  | .ring _ | .h0 _ | .sq1 _ | .vt | .vt' => true
  | _ => false

/-- Deleting `D` of size `3 k + 16` from `sec2SimpleGraph` yields a disjoint union of stars (forest
of height `1 ≤ 2`, `October2021DA.tex`, L702). -/
lemma sec2SimpleGraph_treeHeightTwoDeletion_le {k n kp : ℕ}
    (vec : Fin n → Fin k → ℕ) (tgt : Fin k → ℕ) :
    treeHeightTwoDeletionNumber (sec2SimpleGraph kp vec tgt) ≤ 3 * k + 16 := by
  let D : Set (Sec2Vert kp vec tgt) := {v | sec2InDel v = true}
  have hnotD_xs (s : Fin n) : (Sec2Vert.xs s : Sec2Vert kp vec tgt) ∈ Dᶜ := by simp [D, sec2InDel]
  have hnotD_ys (s : Fin n) : (Sec2Vert.ys s : Sec2Vert kp vec tgt) ∈ Dᶜ := by simp [D, sec2InDel]
  have hnotD_sq2 (x : Sec2Sq2 vec tgt) : (Sec2Vert.sq2 x : Sec2Vert kp vec tgt) ∈ Dᶜ := by
    simp [D, sec2InDel]
  let center : (Dᶜ : Set (Sec2Vert kp vec tgt)) → (Dᶜ : Set (Sec2Vert kp vec tgt)) := fun ⟨v, hv⟩ ↦
    match v with
    | .as s _ => ⟨.xs s, hnotD_xs s⟩
    | .bs s _ => ⟨.ys s, hnotD_ys s⟩
    | .guard2 x _ => ⟨.sq2 x, hnotD_sq2 x⟩
    | w => ⟨w, hv⟩
  have hidem : ∀ u, center (center u) = center u := by
    rintro ⟨v, hv⟩; cases v <;> rfl
  have hstar : IsTreeHeightTwoDeletionSet (sec2SimpleGraph kp vec tgt) D := by
    refine (PaperLib.SimpleGraph.isForestOfHeightLe_one_of_starCenters center hidem
      fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_).mono (by decide)
    simp only [D, Set.mem_compl_iff, Set.mem_ofPred_eq] at hu hv
    have hdir : ∀ {a b : Sec2Vert kp vec tgt}, sec2InDel a ≠ true → sec2InDel b ≠ true →
        (sec2DirAdj vec tgt a b = true ↔
          (∃ s j, a = .xs s ∧ b = .as s j) ∨
          (∃ s j, a = .ys s ∧ b = .bs s j) ∨
          (∃ x g, a = .guard2 x g ∧ b = .sq2 x)) := by
      intro a b ha hb
      cases a <;> simp only [sec2InDel, ne_eq, not_true_eq_false] at ha
      all_goals cases b <;> simp only [sec2InDel, ne_eq, not_true_eq_false] at hb
      all_goals simp only [sec2DirAdj, decide_eq_true_eq, Sec2Vert.xs.injEq, Sec2Vert.as.injEq,
        Sec2Vert.ys.injEq, Sec2Vert.bs.injEq, Sec2Vert.guard2.injEq, Sec2Vert.sq2.injEq,
        reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, Bool.false_eq_true]
      · exact ⟨fun h ↦ by subst h; exact ⟨_, _, rfl, rfl, HEq.rfl⟩,
          fun ⟨_, _, h1, h2, _⟩ ↦ h1.trans h2.symm⟩
      · exact ⟨fun h ↦ by subst h; exact ⟨_, _, rfl, rfl, HEq.rfl⟩,
          fun ⟨_, _, h1, h2, _⟩ ↦ h1.trans h2.symm⟩
      · exact ⟨fun h ↦ ⟨_, _, ⟨rfl, rfl⟩, h.symm⟩, fun ⟨_, _, ⟨h1, _⟩, h2⟩ ↦ h1.trans h2.symm⟩
    change (sec2DirAdj vec tgt u v = true ∨ sec2DirAdj vec tgt v u = true) ↔
      (⟨u, hu⟩ : (Dᶜ : Set _)) ≠ ⟨v, hv⟩ ∧
        (center ⟨u, hu⟩ = ⟨v, hv⟩ ∨ center ⟨v, hv⟩ = ⟨u, hu⟩)
    rw [hdir hu hv, hdir hv hu]
    simp only [ne_eq, Subtype.mk.injEq]
    constructor
    · rintro ((⟨s, j, rfl, rfl⟩ | ⟨s, j, rfl, rfl⟩ | ⟨x, g, rfl, rfl⟩) |
              (⟨s, j, rfl, rfl⟩ | ⟨s, j, rfl, rfl⟩ | ⟨x, g, rfl, rfl⟩)) <;>
        exact ⟨by simp, by dsimp [center]; simp⟩
    · rintro ⟨hne, hc | hc⟩
      · cases u <;> simp only [center, Subtype.mk.injEq] at hc <;> subst hc
        all_goals first | exact (hne rfl).elim | exact .inr (.inl ⟨_, _, rfl, rfl⟩) |
          exact .inr (.inr (.inl ⟨_, _, rfl, rfl⟩)) | exact .inl (.inr (.inr ⟨_, _, rfl, rfl⟩))
      · cases v <;> simp only [center, Subtype.mk.injEq] at hc <;> subst hc
        all_goals first | exact (hne rfl).elim | exact .inl (.inl ⟨_, _, rfl, rfl⟩) |
          exact .inl (.inr (.inl ⟨_, _, rfl, rfl⟩)) | exact .inr (.inr (.inr ⟨_, _, rfl, rfl⟩))
  refine hstar.forestHeightDeletionNum_le.trans ?_
  let Df : Finset (Sec2Vert kp vec tgt) :=
    Finset.univ.image Sec2Vert.ring ∪ Finset.univ.image Sec2Vert.h0 ∪
    Finset.univ.image Sec2Vert.sq1 ∪ {.vt, .vt'}
  have hDeq : D = (Df : Set _) := by
    ext v; cases v <;> simp [D, Df, sec2InDel]
  rw [hDeq, Set.ncard_coe_finset]
  have c1 := Finset.card_image_le (f := Sec2Vert.ring (kp := kp) (vec := vec) (tgt := tgt))
    (s := Finset.univ)
  have c2 := Finset.card_image_le (f := Sec2Vert.h0 (kp := kp) (vec := vec) (tgt := tgt))
    (s := Finset.univ)
  have c3 := Finset.card_image_le (f := Sec2Vert.sq1 (kp := kp) (vec := vec) (tgt := tgt))
    (s := Finset.univ)
  have csq1 : Fintype.card (Sec2Sq1 k) = k + 8 := by
    let e : Sec2Sq1 k ≃ Fin 3 ⊕ Fin (k + 5) :=
      { toFun := fun | .hSq j => .inl j | .vaSq j => .inr j
        invFun := fun | .inl j => .hSq j | .inr j => .vaSq j
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun z ↦ by cases z <;> rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have c4 : ({Sec2Vert.vt, .vt'} : Finset (Sec2Vert kp vec tgt)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))
  have u1 := Finset.card_union_le
    (Finset.univ.image (Sec2Vert.ring (kp := kp) (vec := vec) (tgt := tgt)) ∪
      Finset.univ.image Sec2Vert.h0 ∪ Finset.univ.image Sec2Vert.sq1) {.vt, .vt'}
  have u2 := Finset.card_union_le
    (Finset.univ.image (Sec2Vert.ring (kp := kp) (vec := vec) (tgt := tgt)) ∪
      Finset.univ.image Sec2Vert.h0) (Finset.univ.image Sec2Vert.sq1)
  have u3 := Finset.card_union_le
    (Finset.univ.image (Sec2Vert.ring (kp := kp) (vec := vec) (tgt := tgt)))
    (Finset.univ.image Sec2Vert.h0)
  simp only [Finset.card_univ, Fintype.card_fin, csq1] at c1 c2 c3
  dsimp only [Df]; omega

private def sec2PrevP (k : ℕ) (p : Fin (k + 3)) : Fin (k + 3) :=
  ⟨(p.1 + (k + 2)) % (k + 3), Nat.mod_lt _ (by omega)⟩

private def sec2NextP (k : ℕ) (p : Fin (k + 3)) : Fin (k + 3) :=
  ⟨(p.1 + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩

private lemma sec2_neighbor_spec {k n kp : ℕ} (hn : 1 ≤ n)
    (vec : Fin n → Fin k → ℕ) (tgt : Fin k → ℕ)
    (hmax : ∀ s : Fin n, 1 ≤ sec2VecMax vec s) :
    let prevP := sec2PrevP k; let nextP := sec2NextP k
    let N := sec2BigN vec; let r := sec2BudgetR k kp vec
    let hpSet (p : Fin (k + 3)) : Finset (Sec2Vert kp vec tgt) := Finset.univ.image (Sec2Vert.hp p)
    let fSet : Finset (Sec2Vert kp vec tgt) :=
      Finset.univ.image fun f : Fin 3 ↦ Sec2Vert.ring ⟨k + f.1, by omega⟩
    let hSqSet : Finset (Sec2Vert kp vec tgt) :=
      Finset.univ.image fun j : Fin 3 ↦ Sec2Vert.sq1 (.hSq j)
    let vpSqSet (p : Fin (k + 3)) : Finset (Sec2Vert kp vec tgt) :=
      Finset.univ.image fun j : Fin N ↦ Sec2Vert.sq2 (.vpSq p j)
    let vuSqSet (i : Fin k) : Finset (Sec2Vert kp vec tgt) :=
      Finset.univ.image fun j : Fin (sec2VuSize vec tgt i) ↦ Sec2Vert.sq2 (.vuSq i j)
    let vfSqSet (f : Fin 3) : Finset (Sec2Vert kp vec tgt) :=
      Finset.univ.image fun j : Fin (2 * N) ↦ Sec2Vert.sq2 (.vfSq f j)
    let asSet (s : Fin n) : Finset (Sec2Vert kp vec tgt) := Finset.univ.image (Sec2Vert.as s)
    let bsSet (s : Fin n) : Finset (Sec2Vert kp vec tgt) := Finset.univ.image (Sec2Vert.bs s)
    let allAB : Finset (Sec2Vert kp vec tgt) := Finset.univ.biUnion fun s ↦ asSet s ∪ bsSet s
    let uiA (i : Fin k) : Finset (Sec2Vert kp vec tgt) := Finset.univ.biUnion fun s ↦
      (Finset.univ.filter fun j : Fin (sec2StarSize vec s) ↦ j.1 < vec s i).image (Sec2Vert.as s)
    let asGood (s : Fin n) (j : Fin (sec2StarSize vec s)) : Finset (Sec2Vert kp vec tgt) :=
      ((Finset.univ.filter fun i : Fin k ↦ j.1 < vec s i).image
        fun i : Fin k ↦ Sec2Vert.ring ⟨i.1, by omega⟩) ∪ fSet ∪ {.xs s}
    let asBad (s : Fin n) (j : Fin (sec2StarSize vec s)) : Finset (Sec2Vert kp vec tgt) :=
      (Finset.univ.filter fun l : Fin (k + 5) ↦ l.1 < sec2ADegU vec s j.1 + 5).image
        fun l ↦ Sec2Vert.sq1 (.vaSq l)
    ∃ NF : Sec2Vert kp vec tgt → Finset (Sec2Vert kp vec tgt),
      (∀ S : Finset (Sec2Vert kp vec tgt),
        IsDefensiveAlliance (sec2SimpleGraph kp vec tgt) (S : Set _) ↔
          S.Nonempty ∧ ∀ v ∈ S, (NF v \ S).card ≤ (NF v ∩ S).card + 1) ∧
      (∀ R, IsDefensiveAlliance (sec2SimpleGraph kp vec tgt) R → R.ncard ≤ r →
        (∀ x, .sq1 x ∉ R) ∧ (∀ x, .sq2 x ∉ R) ∧
        Sec2Vert.vt' ∉ R ∧ Sec2Vert.vt ∉ R ∧
        (∀ x g, .guard1 x g ∉ R) ∧ (∀ x g, .guard2 x g ∉ R)) ∧
      (∀ p j, NF (.hp p j) = {.ring p, .ring (nextP p), .h0 p} ∪ hSqSet) ∧
      (∀ p, NF (.h0 p) = hpSet p ∪ vpSqSet p) ∧
      (∀ i : Fin k, let p : Fin (k + 3) := ⟨i.1, by omega⟩
        NF (.ring p) = (hpSet p ∪ hpSet (prevP p)) ∪ uiA i ∪ vuSqSet i) ∧
      (∀ f : Fin 3, let p : Fin (k + 3) := ⟨k + f.1, by omega⟩
        NF (.ring p) = (hpSet p ∪ hpSet (prevP p)) ∪ allAB ∪ vfSqSet f) ∧
      (∀ s j, NF (.as s j) = asGood s j ∪ asBad s j) ∧
      (∀ s j, NF (.bs s j) = insert (.ys s) fSet) ∧
      (∀ s, NF (.xs s) = asSet s) ∧
      (∀ s, NF (.ys s) = bsSet s) := by
  classical
  intro prevP nextP N r hpSet fSet hSqSet vpSqSet vuSqSet vfSqSet asSet bsSet allAB uiA asGood asBad
  set G := sec2SimpleGraph kp vec tgt
  set M := sec2TotalM vec
  have hstar_ge2 : ∀ s : Fin n, 2 ≤ sec2StarSize vec s := fun s ↦ by
    have := hmax s; dsimp [sec2StarSize]; omega
  have hM_ge2 : 2 ≤ M :=
    (hstar_ge2 ⟨0, hn⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hN_ge4 : 4 ≤ N := by change 4 ≤ 2 * M; omega
  have hring_hp_iff (p q : Fin (k + 3)) :
      (p.1 = q.1 ∨ p.1 = (q.1 + 1) % (k + 3)) ↔ (q = p ∨ q = prevP p) := by
    simp only [Fin.ext_iff, prevP, sec2PrevP]
    have hp := p.2; have hq := q.2
    constructor
    · rintro (h | h)
      · exact .inl h.symm
      · right
        by_cases hlast : q.1 + 1 = k + 3
        · have hp0 : p.1 = 0 := by rw [h, hlast, Nat.mod_self]
          have : (k + 2) % (k + 3) = k + 2 := Nat.mod_eq_of_lt (by omega)
          rw [hp0, Nat.zero_add]; omega
        · have hmod : (q.1 + 1) % (k + 3) = q.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hpq : p.1 = q.1 + 1 := by omega
          have h2 : p.1 + (k + 2) = q.1 + (k + 3) := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
    · rintro (h | h)
      · exact .inl h.symm
      · right
        by_cases hp0 : p.1 = 0
        · have hmod : (k + 2) % (k + 3) = k + 2 := Nat.mod_eq_of_lt (by omega)
          rw [hp0, Nat.zero_add] at h
          have hq2 : q.1 + 1 = k + 3 := by omega
          rw [hp0, hq2, Nat.mod_self]
        · have h2 : p.1 + (k + 2) = (p.1 - 1) + (k + 3) := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          rw [h, show p.1 - 1 + 1 = p.1 by omega, Nat.mod_eq_of_lt hp]
  -- Neighbor-finset equations
  have hmemN (a b : Sec2Vert kp vec tgt) :
      b ∈ G.neighborFinset a ↔ sec2DirAdj vec tgt a b = true ∨ sec2DirAdj vec tgt b a = true :=
    G.mem_neighborFinset a b
  have hmem_fSet (v : Sec2Vert kp vec tgt) :
      v ∈ fSet ↔ ∃ p : Fin (k + 3), k ≤ p.1 ∧ v = .ring p := by
    simp only [fSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨⟨k + f.1, by omega⟩, by dsimp; omega, rfl⟩
    · rintro ⟨p, hkp', rfl⟩
      exact ⟨⟨p.1 - k, by omega⟩, congrArg Sec2Vert.ring (Fin.ext (by dsimp; omega))⟩
  have hN_hp (p : Fin (k + 3)) (j : Fin N) :
      G.neighborFinset (.hp p j) = {.ring p, .ring (nextP p), .h0 p} ∪ hSqSet := by
    ext v; rw [hmemN]
    rcases v with q | q | ⟨q, _⟩ | s | s | ⟨s, _⟩ | ⟨s, _⟩ | (_ | _) | x | ⟨_, _⟩ | ⟨_, _⟩ | _ | _
    all_goals simp [sec2DirAdj, hSqSet, nextP, sec2NextP, Fin.ext_iff]
  have hN_h0 (p : Fin (k + 3)) : G.neighborFinset (.h0 p) = hpSet p ∪ vpSqSet p := by
    ext v; rw [hmemN]
    rcases v with _ | _ | ⟨q, _⟩ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | x | (_ | _ | _) | ⟨_, _⟩ | ⟨_, _⟩ |
      _ | _
    all_goals simp [sec2DirAdj, hpSet, vpSqSet, eq_comm]
  have hN_ui (i : Fin k) :
      let p : Fin (k + 3) := ⟨i.1, by omega⟩
      G.neighborFinset (.ring p) = (hpSet p ∪ hpSet (prevP p)) ∪ uiA i ∪ vuSqSet i := by
    intro p; ext v; rw [hmemN]; have hi : p.1 < k := i.2
    rcases v with _ | _ | ⟨q, _⟩ | _ | _ | ⟨s, a⟩ | ⟨_, _⟩ | _ | (⟨_, _⟩ | ⟨i', b⟩ | ⟨f', _⟩) |
      ⟨_, _⟩ | ⟨_, _⟩ | _ | _
    all_goals try (simp [sec2DirAdj, hpSet, uiA, vuSqSet, hi]; done)
    · suffices (p.1 = q.1 ∨ p.1 = (q.1 + 1) % (k + 3)) ↔ (p = q ∨ prevP p = q) by
        simpa [sec2DirAdj, hpSet, uiA, vuSqSet] using this
      exact (hring_hp_iff p q).trans (or_congr eq_comm eq_comm)
    · suffices a.1 < vec s i ↔ ∃ s', ∃ a' : Fin (sec2StarSize vec s'),
          a'.1 < vec s' i ∧ s' = s ∧ HEq a' a by
        simpa [sec2DirAdj, hpSet, uiA, vuSqSet, hi] using this
      exact ⟨fun h ↦ ⟨s, a, h, rfl, HEq.rfl⟩,
        fun ⟨s', a', ha', hs, hae⟩ ↦ by subst hs; obtain rfl := eq_of_heq hae; exact ha'⟩
    · suffices i.1 = i'.1 → ∃ x : Fin (sec2VuSize vec tgt i), HEq x b by
        simpa [sec2DirAdj, hpSet, uiA, vuSqSet, p, Fin.ext_iff] using this
      intro h; have : i' = i := Fin.ext h.symm; subst this; exact ⟨b, HEq.rfl⟩
    · suffices i.1 ≠ k + f'.1 by simpa [sec2DirAdj, hpSet, uiA, vuSqSet, p] using this
      have := i.2; omega
  have hN_fj (f : Fin 3) :
      let p : Fin (k + 3) := ⟨k + f.1, by omega⟩
      G.neighborFinset (.ring p) = (hpSet p ∪ hpSet (prevP p)) ∪ allAB ∪ vfSqSet f := by
    intro p; ext v; rw [hmemN]
    have hnk : ¬ p.1 < k := by dsimp [p]; omega
    have hkle : k ≤ p.1 := by dsimp [p]; omega
    rcases v with _ | _ | ⟨q, _⟩ | _ | _ | ⟨s, a⟩ | ⟨s, b⟩ | _ | (⟨_, _⟩ | ⟨i', _⟩ | ⟨f', _⟩) |
      ⟨_, _⟩ | ⟨_, _⟩ | _ | _
    all_goals try (simp [sec2DirAdj, hnk, hkle, hpSet, allAB, asSet, bsSet, vfSqSet]; done)
    · suffices (p.1 = q.1 ∨ p.1 = (q.1 + 1) % (k + 3)) ↔ (p = q ∨ prevP p = q) by
        simpa [sec2DirAdj, hpSet, allAB, asSet, bsSet, vfSqSet] using this
      exact (hring_hp_iff p q).trans (or_congr eq_comm eq_comm)
    · suffices k + f.1 ≠ i'.1 by
        simpa [sec2DirAdj, hpSet, allAB, asSet, bsSet, vfSqSet, p] using this
      have := i'.2; omega
    · simp [sec2DirAdj, hpSet, allAB, asSet, bsSet, vfSqSet, p, Fin.ext_iff]
  have hN_as (s : Fin n) (j : Fin (sec2StarSize vec s)) :
      G.neighborFinset (.as s j) = asGood s j ∪ asBad s j := by
    ext v; rw [hmemN]
    simp only [Finset.mem_union, asGood, asBad, hmem_fSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases v with p | _ | ⟨_, _⟩ | s' | _ | ⟨_, _⟩ | ⟨_, _⟩ | (_ | l) | _ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _
    all_goals simp only [sec2DirAdj, decide_eq_true_eq, Bool.false_eq_true, or_false, false_or,
      Sec2Vert.ring.injEq, Sec2Vert.xs.injEq, Sec2Vert.sq1.injEq, Sec2Sq1.vaSq.injEq, reduceCtorEq,
      and_false, exists_false]
    · by_cases hlt : p.1 < k
      · simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
        refine ⟨fun hj ↦ .inl ⟨⟨p.1, hlt⟩, hj, rfl⟩, ?_⟩
        rintro (⟨i, hj, he⟩ | ⟨q, hkq, rfl⟩)
        · have hi : i = ⟨p.1, hlt⟩ := Fin.ext (congrArg (Fin.val (n := k + 3)) he)
          rwa [hi] at hj
        · omega
      · simp only [hlt, ↓reduceDIte, true_iff]
        exact .inr ⟨p, Nat.le_of_not_lt hlt, rfl⟩
    · exact ⟨fun h ↦ ⟨l, h, rfl⟩, fun ⟨l', h, he⟩ ↦ he ▸ h⟩
  have hN_bs (s : Fin n) (j : Fin (sec2StarSize vec s)) :
      G.neighborFinset (.bs s j) = insert (.ys s) fSet := by
    ext v; rw [hmemN, Finset.mem_insert, hmem_fSet]
    cases v <;> simp only [sec2DirAdj, decide_eq_true_eq, Bool.false_eq_true, or_false, false_or,
      Sec2Vert.ring.injEq, Sec2Vert.ys.injEq, reduceCtorEq, and_false, exists_false]
    · rename_i p; exact ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨q, hq, he⟩ ↦ he ▸ hq⟩
  have hN_xs (s : Fin n) : G.neighborFinset (.xs s) = asSet s := by
    ext v; rw [hmemN]
    cases v <;> simp only [sec2DirAdj, asSet, Finset.mem_image, Finset.mem_univ, true_and,
      decide_eq_true_eq, Bool.false_eq_true, or_false, Sec2Vert.as.injEq, reduceCtorEq,
      exists_false]
    rename_i s' a
    exact ⟨fun h ↦ by subst h; exact ⟨a, rfl, HEq.rfl⟩, fun ⟨_, hs, _⟩ ↦ hs⟩
  have hN_ys (s : Fin n) : G.neighborFinset (.ys s) = bsSet s := by
    ext v; rw [hmemN]
    cases v <;> simp only [sec2DirAdj, bsSet, Finset.mem_image, Finset.mem_univ, true_and,
      decide_eq_true_eq, Bool.false_eq_true, or_false, Sec2Vert.bs.injEq, reduceCtorEq,
      exists_false]
    rename_i s' b
    exact ⟨fun h ↦ by subst h; exact ⟨b, rfl, HEq.rfl⟩, fun ⟨_, hs, _⟩ ↦ hs⟩
  have hno_aux : ∀ (R : Set (Sec2Vert kp vec tgt)),
      IsDefensiveAlliance G R → R.ncard ≤ r →
      (∀ x, .sq1 x ∉ R) ∧ (∀ x, .sq2 x ∉ R) ∧
      Sec2Vert.vt' ∉ R ∧ Sec2Vert.vt ∉ R ∧
      (∀ x g, .guard1 x g ∉ R) ∧ (∀ x g, .guard2 x g ∉ R) := by
    intro R hDA hRle
    let Rf : Finset (Sec2Vert kp vec tgt) := R.toFinset
    have hRcoe : (Rf : Set (Sec2Vert kp vec tgt)) = R := Set.coe_toFinset R
    have hDAf := (PaperLib.SimpleGraph.isDefensiveAlliance_coe_iff_card_neighborFinset
      (G := G) (S := Rf)).mp (hRcoe ▸ hDA)
    have hdeg_lt (v : Sec2Vert kp vec tgt) (hv : v ∈ Rf) :
        (G.neighborFinset v).card < 2 * r + 2 := by
      have h1 := hDA.neighborSet_ncard_lt_two_mul_ncard (hRcoe ▸ Finset.mem_coe.mpr hv)
      rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at h1; omega
    have hbig {v : Sec2Vert kp vec tgt} (f : Fin (sec2GuardSize k kp vec) → Sec2Vert kp vec tgt)
        (hf : Function.Injective f) (hadj : ∀ g, f g ∈ G.neighborFinset v) : v ∉ Rf := fun hv ↦ by
      have hc : (Finset.univ.image f).card = 2 * r + 2 := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]; rfl
      have hsub : Finset.univ.image f ⊆ G.neighborFinset v := fun w hw ↦ by
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hw; exact hadj g
      exact absurd (hc ▸ Finset.card_le_card hsub) (not_le_of_gt (hdeg_lt v hv))
    have hno_sq1 (x : Sec2Sq1 k) : .sq1 x ∉ Rf :=
      hbig (Sec2Vert.guard1 x) (fun _ _ h ↦ by cases h; rfl) fun _ ↦
        (hmemN _ _).mpr (.inl (by simp [sec2DirAdj]))
    have hno_sq2 (x : Sec2Sq2 vec tgt) : .sq2 x ∉ Rf :=
      hbig (Sec2Vert.guard2 x) (fun _ _ h ↦ by cases h; rfl) fun _ ↦
        (hmemN _ _).mpr (.inr (by simp [sec2DirAdj]))
    have hno_vt' : Sec2Vert.vt' ∉ Rf :=
      hbig (Sec2Vert.guard1 (.hSq 0)) (fun _ _ h ↦ by cases h; rfl)
        fun _ ↦ (hmemN _ _).mpr (.inl rfl)
    have hno_vt : Sec2Vert.vt ∉ Rf :=
      hbig (Sec2Vert.guard2 (.vfSq 0 ⟨0, by omega⟩)) (fun _ _ h ↦ by cases h; rfl)
        fun _ ↦ (hmemN _ _).mpr (.inr rfl)
    have hpair {v a b : Sec2Vert kp vec tgt} (hab : a ≠ b) (ha : a ∉ Rf) (hb : b ∉ Rf)
        (hN : G.neighborFinset v = {a, b}) : v ∉ Rf := fun hv ↦ by
      have hp := hDAf.2 v hv
      have hd : Disjoint ({a, b} : Finset _) Rf := by simp [ha, hb]
      rw [hN, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.sdiff_eq_self_of_disjoint hd,
        Finset.card_empty, Finset.card_pair hab] at hp; omega
    have hno_g1 (x : Sec2Sq1 k) (g : Fin (sec2GuardSize k kp vec)) : .guard1 x g ∉ Rf :=
      hpair (by simp) (hno_sq1 x) hno_vt' (by ext v; rw [hmemN]; cases v <;> simp [sec2DirAdj])
    have hno_g2 (x : Sec2Sq2 vec tgt) (g : Fin (sec2GuardSize k kp vec)) : .guard2 x g ∉ Rf :=
      hpair (by simp) (hno_sq2 x) hno_vt
        (by ext v; rw [hmemN]; cases v <;> simp [sec2DirAdj, eq_comm])
    exact ⟨fun x hx ↦ hno_sq1 x (Finset.mem_coe.mp (hRcoe.symm ▸ hx)),
      fun x hx ↦ hno_sq2 x (Finset.mem_coe.mp (hRcoe.symm ▸ hx)),
      fun hx ↦ hno_vt' (Finset.mem_coe.mp (hRcoe.symm ▸ hx)),
      fun hx ↦ hno_vt (Finset.mem_coe.mp (hRcoe.symm ▸ hx)),
      fun x g hx ↦ hno_g1 x g (Finset.mem_coe.mp (hRcoe.symm ▸ hx)),
      fun x g hx ↦ hno_g2 x g (Finset.mem_coe.mp (hRcoe.symm ▸ hx))⟩
  exact ⟨fun v ↦ G.neighborFinset v, fun S ↦
    PaperLib.SimpleGraph.isDefensiveAlliance_coe_iff_card_neighborFinset G S,
    hno_aux, hN_hp, hN_h0, hN_ui, hN_fj, hN_as, hN_bs, hN_xs, hN_ys⟩

/-- Core equivalence of Theorem 1 (`October2021DA.tex`, L705–828): under `1 ≤ k`, `1 ≤ n`,
`∀ s, 1 ≤ max(s)`, and `∀ i, t(i) ≤ ∑_s s(i)`, the bipartite graph `sec2SimpleGraph kp vec tgt`
contains a defensive alliance of size at most `r` if and only if there exists `S' ⊆ Fin n` with
`|S'| ≤ kp` and `∀ i, t(i) ≤ ∑_{s ∈ S'} s(i)`. -/
lemma sec2SimpleGraph_da_iff {k n kp : ℕ} (_hk : 1 ≤ k) (hn : 1 ≤ n)
    (vec : Fin n → Fin k → ℕ) (tgt : Fin k → ℕ)
    (hmax : ∀ s : Fin n, 1 ≤ sec2VecMax vec s)
    (_htgt : ∀ i : Fin k, tgt i ≤ sec2CoordSum vec i) :
    (∃ R : Set (Sec2Vert kp vec tgt),
        IsDefensiveAlliance (sec2SimpleGraph kp vec tgt) R ∧
        R.ncard ≤ sec2BudgetR k kp vec) ↔
      (∃ S' : Finset (Fin n), S'.card ≤ kp ∧ ∀ i : Fin k, tgt i ≤ ∑ s ∈ S', vec s i) := by
  classical
  obtain ⟨NF, hiff_coe, hno_aux, hN_hp, hN_h0, hN_ui, hN_fj, hN_as, hN_bs, hN_xs, hN_ys⟩ :=
    sec2_neighbor_spec (kp := kp) hn vec tgt hmax
  generalize IsDefensiveAlliance (sec2SimpleGraph kp vec tgt) = isDA at hiff_coe hno_aux ⊢
  set prevP := sec2PrevP k; set nextP := sec2NextP k
  set M := sec2TotalM vec; set N := sec2BigN vec; set r := sec2BudgetR k kp vec
  have hstar_ge2 : ∀ s : Fin n, 2 ≤ sec2StarSize vec s := fun s ↦ by
    have := hmax s; dsimp [sec2StarSize]; omega
  have hM_ge2 : 2 ≤ M :=
    (hstar_ge2 ⟨0, hn⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hN_eq : N = 2 * M := rfl
  have hN_ge4 : 4 ≤ N := by omega
  have hsig_lt (i : Fin k) : sec2CoordSum vec i < M := sec2CoordSum_lt_totalM hn vec i
  have hprev_ne (p : Fin (k + 3)) : prevP p ≠ p := by
    intro h; have he := congrArg Fin.val h; dsimp [prevP, sec2PrevP] at he; have hp := p.2
    by_cases hp0 : p.1 = 0
    · rw [hp0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at he; omega
    · rw [show p.1 + (k + 2) = (p.1 - 1) + (k + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at he; omega
  have hnext_ne (p : Fin (k + 3)) : nextP p ≠ p := by
    intro h; have he := congrArg Fin.val h; dsimp [nextP, sec2NextP] at he; have hp := p.2
    by_cases hlast : p.1 + 1 = k + 3
    · rw [hlast, Nat.mod_self] at he; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at he; omega
  set hpSet : Fin (k + 3) → Finset (Sec2Vert kp vec tgt) :=
    fun p ↦ Finset.univ.image (Sec2Vert.hp p)
  set fSet : Finset (Sec2Vert kp vec tgt) :=
    Finset.univ.image fun f : Fin 3 ↦ Sec2Vert.ring ⟨k + f.1, by omega⟩
  set hSqSet : Finset (Sec2Vert kp vec tgt) :=
    Finset.univ.image fun j : Fin 3 ↦ Sec2Vert.sq1 (.hSq j)
  set vpSqSet : Fin (k + 3) → Finset (Sec2Vert kp vec tgt) := fun p ↦
    Finset.univ.image fun j : Fin N ↦ Sec2Vert.sq2 (.vpSq p j)
  set vuSqSet : ∀ i : Fin k, Finset (Sec2Vert kp vec tgt) := fun i ↦
    Finset.univ.image fun j : Fin (sec2VuSize vec tgt i) ↦ Sec2Vert.sq2 (.vuSq i j)
  set vfSqSet : Fin 3 → Finset (Sec2Vert kp vec tgt) := fun f ↦
    Finset.univ.image fun j : Fin (2 * N) ↦ Sec2Vert.sq2 (.vfSq f j)
  set asSet : ∀ s : Fin n, Finset (Sec2Vert kp vec tgt) := fun s ↦ Finset.univ.image (Sec2Vert.as s)
  set bsSet : ∀ s : Fin n, Finset (Sec2Vert kp vec tgt) := fun s ↦ Finset.univ.image (Sec2Vert.bs s)
  set allAB : Finset (Sec2Vert kp vec tgt) := Finset.univ.biUnion fun s ↦ asSet s ∪ bsSet s
  set uiA : Fin k → Finset (Sec2Vert kp vec tgt) := fun i ↦ Finset.univ.biUnion fun s ↦
    (Finset.univ.filter fun j : Fin (sec2StarSize vec s) ↦ j.1 < vec s i).image (Sec2Vert.as s)
  set asGood : ∀ s, Fin (sec2StarSize vec s) → Finset (Sec2Vert kp vec tgt) := fun s j ↦
    ((Finset.univ.filter fun i : Fin k ↦ j.1 < vec s i).image
      fun i : Fin k ↦ Sec2Vert.ring ⟨i.1, by omega⟩) ∪ fSet ∪ {.xs s}
  set asBad : ∀ s, Fin (sec2StarSize vec s) → Finset (Sec2Vert kp vec tgt) := fun s j ↦
    (Finset.univ.filter fun l : Fin (k + 5) ↦ l.1 < sec2ADegU vec s j.1 + 5).image
      fun l ↦ Sec2Vert.sq1 (.vaSq l)
  have hcard_hp (p : Fin (k + 3)) : (hpSet p).card = N := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hcard_fSet : fSet.card = 3 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (by
      have := congrArg (Fin.val (n :=
        k + 3)) (Sec2Vert.ring.inj h); change k + a.1 = k + b.1 at this
      omega), Finset.card_univ, Fintype.card_fin]
  have hcard_hSq : hSqSet.card = 3 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hcard_vpSq (p : Fin (k + 3)) : (vpSqSet p).card = N := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hcard_vuSq (i : Fin k) : (vuSqSet i).card = sec2VuSize vec tgt i := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hcard_vfSq (f : Fin 3) : (vfSqSet f).card = 2 * N := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hcard_as (s : Fin n) : (asSet s).card = sec2StarSize vec s := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hcard_bs (s : Fin n) : (bsSet s).card = sec2StarSize vec s := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hcard_allAB : allAB.card = 2 * M := by
    rw [Finset.card_biUnion (fun s _ s' _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ hne (by
      simp only [Finset.mem_union, asSet, bsSet, Finset.mem_image, Finset.mem_univ,
        true_and] at h1 h2
      rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h <;> rfl))]
    have hper (s : Fin n) : (asSet s ∪ bsSet s).card = 2 * sec2StarSize vec s := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        cases h), hcard_as, hcard_bs]; omega
    simp_rw [hper, ← Finset.mul_sum]; rfl
  have hcard_uiA_s (i : Fin k) (s : Fin n) :
      ((Finset.univ.filter fun j : Fin (sec2StarSize vec s) ↦ j.1 < vec s i).image
        (Sec2Vert.as (kp := kp) (tgt := tgt) s)).card = vec s i := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl]
    have hlt : vec s i < sec2StarSize vec s := Nat.lt_succ_of_le (le_sec2VecMax vec s i)
    let e : Fin (vec s i) ≃
        {j : Fin (sec2StarSize vec s) // j ∈ Finset.univ.filter fun j : Fin _ ↦ j.1 < vec s i} :=
      ⟨fun a ↦ ⟨⟨a.1, a.2.trans hlt⟩, by simp [a.2]⟩,
       fun ⟨j, hj⟩ ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hcard_uiA (i : Fin k) : (uiA i).card = sec2CoordSum vec i := by
    rw [Finset.card_biUnion (fun s _ s' _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ hne (by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      cases h; rfl))]; simp_rw [hcard_uiA_s]; rfl
  have hmem_fSet (v : Sec2Vert kp vec tgt) :
      v ∈ fSet ↔ ∃ p : Fin (k + 3), k ≤ p.1 ∧ v = .ring p := by
    simp only [fSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨⟨k + f.1, by omega⟩, by change k ≤ k + f.1; omega, rfl⟩
    · rintro ⟨p, hkp', rfl⟩
      refine ⟨⟨p.1 - k, by omega⟩, congrArg Sec2Vert.ring (Fin.ext ?_)⟩
      change k + (p.1 - k) = p.1; omega
  have hcard_asGood (s : Fin n) (j : Fin (sec2StarSize vec s)) :
      (asGood s j).card = sec2ADegU vec s j.1 + 4 := by
    let uPart : Finset (Sec2Vert kp vec tgt) :=
      (Finset.univ.filter fun i : Fin k ↦ j.1 < vec s i).image
      fun i : Fin k ↦ Sec2Vert.ring ⟨i.1, by omega⟩
    have hu : uPart.card = sec2ADegU vec s j.1 := Finset.card_image_of_injective _ fun a b h ↦
      Fin.ext (congrArg (Fin.val (n := k + 3)) (Sec2Vert.ring.inj h))
    have hd1 : Disjoint uPart fSet := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨p, _, he⟩ := (hmem_fSet _).mp h2
      have hv := congrArg (Fin.val (n := k + 3)) (Sec2Vert.ring.inj he)
      change i.1 = p.1 at hv; have := i.2; omega
    rw [show asGood s j = (uPart ∪ fSet) ∪ {.xs s} from rfl,
      Finset.card_union_of_disjoint (by simp [uPart, fSet]),
      Finset.card_union_of_disjoint hd1, hu, hcard_fSet, Finset.card_singleton]
  have hcard_asBad (s : Fin n) (j : Fin (sec2StarSize vec s)) :
      (asBad s j).card = sec2ADegU vec s j.1 + 5 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ Sec2Sq1.vaSq.inj (Sec2Vert.sq1.inj h)]
    have hle : sec2ADegU vec s j.1 ≤ k := (Finset.card_filter_le _ _).trans (by simp)
    let e : Fin (sec2ADegU vec s j.1 + 5) ≃ {l : Fin (k + 5) //
        l ∈ Finset.univ.filter fun l : Fin (k + 5) ↦ l.1 < sec2ADegU vec s j.1 + 5} :=
      ⟨fun a ↦ ⟨⟨a.1, by omega⟩, by simp [a.2]⟩, fun ⟨l, hl⟩ ↦ ⟨l.1, (Finset.mem_filter.mp hl).2⟩,
       fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hdisj_as (s : Fin n) (j : Fin (sec2StarSize vec s)) : Disjoint (asGood s j) (asBad s j) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [asGood, Finset.mem_union, hmem_fSet, Finset.mem_image, Finset.mem_singleton,
        reduceCtorEq, and_false, exists_false, or_self] at h1
  let vTri : Finset (Sec2Vert kp vec tgt) :=
    Finset.univ.image Sec2Vert.ring ∪ Finset.univ.image Sec2Vert.h0 ∪ Finset.univ.biUnion hpSet
  have hcard_vTri : vTri.card = (k + 3) * N + 2 * k + 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2'; simp at h1),
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        cases h),
      Finset.card_image_of_injective _ fun _ _ h ↦ Sec2Vert.ring.inj h,
      Finset.card_image_of_injective _ fun _ _ h ↦ Sec2Vert.h0.inj h,
      Finset.card_biUnion (fun p _ q _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ hne (by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        exact (Sec2Vert.hp.inj h).1.symm))]
    simp_rw [hcard_hp]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul]; omega
  have hprot_of_split {Rf : Finset (Sec2Vert kp vec tgt)} {v : Sec2Vert kp vec tgt}
      (A B : Finset (Sec2Vert kp vec tgt)) (hN : NF v = A ∪ B)
      (hA : A ⊆ Rf) (hB : Disjoint B Rf) (hle : B.card ≤ A.card + 1) :
      (NF v \ Rf).card ≤ (NF v ∩ Rf).card + 1 := by
    rw [hN, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
      Finset.disjoint_iff_inter_eq_empty.mp hB, Finset.union_empty, Finset.union_sdiff_distrib,
      Finset.sdiff_eq_empty_iff_subset.mpr hA, Finset.empty_union,
      Finset.sdiff_eq_self_of_disjoint hB]; exact hle
  have hcard_hp2 (p : Fin (k + 3)) : (hpSet p ∪ hpSet (prevP p)).card = 2 * N := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 ↦ hprev_ne p (by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      exact (Sec2Vert.hp.inj h).1)), hcard_hp, hcard_hp]; omega
  constructor
  · rintro ⟨R, hDA, hRle⟩
    obtain ⟨hno_sq1', hno_sq2', hno_vt'', hno_vt0, hno_g1', hno_g2'⟩ := hno_aux R hDA hRle
    let Rf : Finset (Sec2Vert kp vec tgt) := R.toFinset
    have hno_sq1 (x : Sec2Sq1 k) : .sq1 x ∉ Rf := fun h ↦ hno_sq1' x (Set.mem_toFinset.mp h)
    have hno_sq2 (x : Sec2Sq2 vec tgt) : .sq2 x ∉ Rf := fun h ↦ hno_sq2' x (Set.mem_toFinset.mp h)
    have hno_vt' : Sec2Vert.vt' ∉ Rf := fun h ↦ hno_vt'' (Set.mem_toFinset.mp h)
    have hno_vt : Sec2Vert.vt ∉ Rf := fun h ↦ hno_vt0 (Set.mem_toFinset.mp h)
    have hno_g1 (x : Sec2Sq1 k) (g : Fin (sec2GuardSize k kp vec)) : .guard1 x g ∉ Rf :=
      fun h ↦ hno_g1' x g (Set.mem_toFinset.mp h)
    have hno_g2 (x : Sec2Sq2 vec tgt) (g : Fin (sec2GuardSize k kp vec)) : .guard2 x g ∉ Rf :=
      fun h ↦ hno_g2' x g (Set.mem_toFinset.mp h)
    have hRcoe : (Rf : Set (Sec2Vert kp vec tgt)) = R := Set.coe_toFinset R
    have hRf_card : Rf.card ≤ r := by rwa [← Set.ncard_eq_toFinset_card']
    have hDAf := (hiff_coe Rf).mp (hRcoe ▸ hDA)
    have hprot (v : Sec2Vert kp vec tgt) (hv : v ∈ Rf) :
        (NF v \ Rf).card ≤ (NF v ∩ Rf).card + 1 := hDAf.2 v hv
    have hforce {v : Sec2Vert kp vec tgt} {A B : Finset (Sec2Vert kp vec tgt)}
        (hv : v ∈ Rf) (hN : NF v = A ∪ B) (hdAB : Disjoint A B) (hdBR : Disjoint B Rf)
        (hle : A.card ≤ B.card) : A ⊆ Rf := by
      have hp := hprot v hv
      rw [hN, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdBR,
        Finset.union_empty, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdBR,
        Finset.card_union_of_disjoint (hdAB.mono_left Finset.sdiff_subset)] at hp
      have htot := Finset.card_sdiff_add_card_inter A Rf
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; omega
    -- Step 2 (`L751–776`): local propagation inside `V_△`
    have hhp_mem (p : Fin (k + 3)) (j : Fin N) (hj : .hp p j ∈ Rf) :
        .ring p ∈ Rf ∧ .ring (nextP p) ∈ Rf ∧ .h0 p ∈ Rf := by
      have hsub := hforce hj (hN_hp p j)
        (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; simp at h1)
        (Finset.disjoint_left.mpr fun v hv hR ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; exact hno_sq1 _ hR)
        (by rw [hcard_hSq, Finset.card_insert_of_notMem (by simp [(hnext_ne p).symm]),
              Finset.card_pair (by simp)])
      exact ⟨hsub (Finset.mem_insert_self _ _),
        hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    have hh0_mem (p : Fin (k + 3)) (hh : .h0 p ∈ Rf) : hpSet p ⊆ Rf :=
      hforce hh (hN_h0 p)
        (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h)
        (Finset.disjoint_left.mpr fun v hv hR ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; exact hno_sq2 _ hR)
        (by rw [hcard_hp, hcard_vpSq])
    have hring_step (p : Fin (k + 3)) (hpr : .ring p ∈ Rf) :
        hpSet p ⊆ Rf ∧ .h0 p ∈ Rf ∧ .ring (nextP p) ∈ Rf := by
      have hhp_sub : hpSet p ⊆ Rf := by
        by_contra hnot
        have hdisj_hp : Disjoint (hpSet p) Rf := Finset.disjoint_left.mpr fun v hv hR ↦ hnot <| by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact hh0_mem p (hhp_mem p j hR).2.2
        by_cases hlt : p.1 < k
        · let i : Fin k := ⟨p.1, hlt⟩
          have hNui := hN_ui i
          change NF (.ring p) = (hpSet p ∪ hpSet (prevP p)) ∪ uiA i ∪ vuSqSet i at hNui
          have hdVu : Disjoint (vuSqSet i) Rf := Finset.disjoint_left.mpr fun v hv hR ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; exact hno_sq2 _ hR
          have hout_sub : hpSet p ∪ vuSqSet i ⊆ NF (.ring p) \ Rf := fun v hv ↦ by
            rw [Finset.mem_sdiff, hNui]
            rcases Finset.mem_union.mp hv with h1 | h2
            · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1)),
                Finset.disjoint_left.mp hdisj_hp h1⟩
            · exact ⟨Finset.mem_union_right _ h2, Finset.disjoint_left.mp hdVu h2⟩
          have hin_sub : NF (.ring p) ∩ Rf ⊆ hpSet (prevP p) ∪ uiA i := fun v hv ↦ by
            obtain ⟨hN, hR⟩ := Finset.mem_inter.mp hv
            rw [hNui] at hN
            rcases Finset.mem_union.mp hN with h123 | h4
            · rcases Finset.mem_union.mp h123 with h12 | h3
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · exact (Finset.disjoint_left.mp hdisj_hp h1 hR).elim
                · exact Finset.mem_union_left _ h2
              · exact Finset.mem_union_right _ h3
            · exact (Finset.disjoint_left.mp hdVu h4 hR).elim
          have hout_c : (hpSet p ∪ vuSqSet i).card = N + sec2VuSize vec tgt i := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h),
              hcard_hp, hcard_vuSq]
          have hin_c := (Finset.card_le_card hin_sub).trans
            ((Finset.card_union_le _ _).trans (by rw [hcard_hp, hcard_uiA]))
          have hout_le := hout_c ▸ Finset.card_le_card hout_sub
          have hp := hprot _ hpr
          have hvu : sec2VuSize vec tgt i = 2 * N + 2 * tgt i - sec2CoordSum vec i := rfl
          have hs := hsig_lt i
          omega
        · let f : Fin 3 := ⟨p.1 - k, by omega⟩
          have hpeq : p = ⟨k + f.1, by omega⟩ := Fin.ext (by dsimp [f]; omega)
          have hNfj : NF (.ring p) = (hpSet p ∪ hpSet (prevP p)) ∪ allAB ∪ vfSqSet f := by
            have h0 := hN_fj f; dsimp only at h0; rwa [← hpeq] at h0
          have hdVf : Disjoint (vfSqSet f) Rf := Finset.disjoint_left.mpr fun v hv hR ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; exact hno_sq2 _ hR
          have hout_sub : hpSet p ∪ vfSqSet f ⊆ NF (.ring p) \ Rf := fun v hv ↦ by
            rw [Finset.mem_sdiff, hNfj]
            rcases Finset.mem_union.mp hv with h1 | h2
            · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ h1)), Finset.disjoint_left.mp hdisj_hp h1⟩
            · exact ⟨Finset.mem_union_right _ h2, Finset.disjoint_left.mp hdVf h2⟩
          have hin_sub : NF (.ring p) ∩ Rf ⊆ hpSet (prevP p) ∪ allAB := fun v hv ↦ by
            obtain ⟨hN, hR⟩ := Finset.mem_inter.mp hv
            rw [hNfj] at hN
            rcases Finset.mem_union.mp hN with h123 | h4
            · rcases Finset.mem_union.mp h123 with h12 | h3
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · exact (Finset.disjoint_left.mp hdisj_hp h1 hR).elim
                · exact Finset.mem_union_left _ h2
              · exact Finset.mem_union_right _ h3
            · exact (Finset.disjoint_left.mp hdVf h4 hR).elim
          have hout_c : (hpSet p ∪ vfSqSet f).card = 3 * N := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h),
              hcard_hp, hcard_vfSq]; omega
          have hin_c := (Finset.card_le_card hin_sub).trans
            ((Finset.card_union_le _ _).trans (by rw [hcard_hp, hcard_allAB]))
          have hout_le := hout_c ▸ Finset.card_le_card hout_sub
          have hp := hprot _ hpr
          omega
      have hj0 : Sec2Vert.hp p ⟨0, by omega⟩ ∈ Rf :=
        hhp_sub (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have ⟨_, hnx, hh0⟩ := hhp_mem p ⟨0, by omega⟩ hj0
      exact ⟨hhp_sub, hh0, hnx⟩
    have hvTri_of_ring (p0 : Fin (k + 3)) (hp0 : .ring p0 ∈ Rf) : vTri ⊆ Rf := by
      have hwalk : ∀ d : ℕ, .ring (⟨(p0.1 + d) % (k + 3), Nat.mod_lt _ (by omega)⟩ :
          Fin (k + 3)) ∈ Rf := by
        intro d; induction d with
        | zero => simpa [Nat.mod_eq_of_lt p0.2] using hp0
        | succ d ih =>
            have hnx := (hring_step _ ih).2.2
            have heq : nextP ⟨(p0.1 + d) % (k + 3), Nat.mod_lt _ (by omega)⟩ =
                ⟨(p0.1 + (d + 1)) % (k + 3), Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp [nextP, sec2NextP]
              rw [Nat.mod_add_mod, Nat.add_assoc]
            rwa [heq] at hnx
      have hall_ring : ∀ q : Fin (k + 3), .ring q ∈ Rf := fun q ↦ by
        have h := hwalk (q.1 + (k + 3) - p0.1)
        have heq : (p0.1 + (q.1 + (k + 3) - p0.1)) % (k + 3) = q.1 := by
          have : p0.1 + (q.1 + (k + 3) - p0.1) = q.1 + (k + 3) := by have := p0.2; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt q.2]
        convert h using 2; exact Fin.ext heq.symm
      intro v hv
      simp only [vTri, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion] at hv
      rcases hv with (⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨q, hq⟩
      · exact hall_ring q
      · exact (hring_step q (hall_ring q)).2.1
      · exact (hring_step q (hall_ring q)).1 hq
    -- Protection of any `a^s_j ∈ Rf` forces all of `asGood s j` (in particular `x_s` and `F`) in
    -- `Rf`
    have has_mem (s : Fin n) (j : Fin (sec2StarSize vec s)) (ha : .as s j ∈ Rf) :
        asGood s j ⊆ Rf := by
      have hdB : Disjoint (asBad s j) Rf := Finset.disjoint_left.mpr fun v hv hR ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; exact hno_sq1 _ hR
      have hp := hprot _ ha
      rw [hN_as, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdB,
        Finset.union_empty,
        Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdB,
        Finset.card_union_of_disjoint ((hdisj_as s j).mono_left Finset.sdiff_subset),
        hcard_asBad] at hp
      have htot := Finset.card_sdiff_add_card_inter (asGood s j) Rf
      rw [hcard_asGood] at htot
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; omega
    have hbs_mem (s : Fin n) (j : Fin (sec2StarSize vec s)) (hb : .bs s j ∈ Rf) :
        ∃ f : Fin 3, .ring ⟨k + f.1, by omega⟩ ∈ Rf := by
      by_contra hno; push Not at hno
      have hdf : Disjoint fSet Rf := Finset.disjoint_left.mpr fun v hv hR ↦ by
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hv; exact hno f hR
      have hin : (NF (.bs s j) ∩ Rf).card ≤ 1 := by
        have hsub : NF (.bs s j) ∩ Rf ⊆ {.ys s} := fun v hv ↦ by
          obtain ⟨hN, hR⟩ := Finset.mem_inter.mp hv
          rw [hN_bs, Finset.mem_insert] at hN
          exact Finset.mem_singleton.mpr (hN.resolve_right fun hf ↦
            Finset.disjoint_left.mp hdf hf hR)
        exact (Finset.card_le_card hsub).trans (by simp)
      have hout : 3 ≤ (NF (.bs s j) \ Rf).card := by
        have hsub : fSet ⊆ NF (.bs s j) \ Rf := fun v hv ↦
          Finset.mem_sdiff.mpr ⟨by rw [hN_bs]; exact Finset.mem_insert_of_mem hv,
            Finset.disjoint_left.mp hdf hv⟩
        exact hcard_fSet ▸ Finset.card_le_card hsub
      have hp := hprot _ hb; omega
    -- Step 3 (`L777–791`): since `Rf` is nonempty, `vTri ⊆ Rf`
    have hvTri_sub : vTri ⊆ Rf := by
      obtain ⟨v0, hv0⟩ := hDAf.1
      cases v0 with
      | ring p => exact hvTri_of_ring p hv0
      | h0 p =>
          have hj : Sec2Vert.hp p ⟨0, by omega⟩ ∈ Rf :=
            hh0_mem p hv0 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          exact hvTri_of_ring p (hhp_mem p _ hj).1
      | hp p j => exact hvTri_of_ring p (hhp_mem p j hv0).1
      | as s j =>
          have hf0 : Sec2Vert.ring ⟨k, by omega⟩ ∈ Rf :=
            has_mem s j hv0 (Finset.mem_union_left _ (Finset.mem_union_right _
              ((hmem_fSet _).mpr ⟨⟨k, by omega⟩, le_rfl, rfl⟩)))
          exact hvTri_of_ring _ hf0
      | xs s =>
          have hex : ∃ j : Fin (sec2StarSize vec s), .as s j ∈ Rf := by
            by_contra hno; push Not at hno
            have hd : Disjoint (asSet s) Rf := Finset.disjoint_left.mpr fun v hv hR ↦ by
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hno j hR
            have hp := hprot _ hv0
            rw [hN_xs, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty,
              Finset.sdiff_eq_self_of_disjoint hd, hcard_as] at hp
            have := hstar_ge2 s; omega
          obtain ⟨j, hj⟩ := hex
          exact hvTri_of_ring ⟨k, by omega⟩
            (has_mem s j hj (Finset.mem_union_left _ (Finset.mem_union_right _
              ((hmem_fSet _).mpr ⟨⟨k, by omega⟩, le_rfl, rfl⟩))))
      | bs s j =>
          obtain ⟨f, hf⟩ := hbs_mem s j hv0
          exact hvTri_of_ring _ hf
      | ys s =>
          have hex : ∃ j : Fin (sec2StarSize vec s), .bs s j ∈ Rf := by
            by_contra hno; push Not at hno
            have hd : Disjoint (bsSet s) Rf := Finset.disjoint_left.mpr fun v hv hR ↦ by
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hno j hR
            have hp := hprot _ hv0
            rw [hN_ys, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty,
              Finset.sdiff_eq_self_of_disjoint hd, hcard_bs] at hp
            have := hstar_ge2 s; omega
          obtain ⟨j, hj⟩ := hex
          obtain ⟨f, hf⟩ := hbs_mem s j hj
          exact hvTri_of_ring _ hf
      | sq1 x => exact (hno_sq1 x hv0).elim
      | sq2 x => exact (hno_sq2 x hv0).elim
      | guard1 x g => exact (hno_g1 x g hv0).elim
      | guard2 x g => exact (hno_g2 x g hv0).elim
      | vt => exact (hno_vt hv0).elim
      | vt' => exact (hno_vt' hv0).elim
    -- Step 4 (`L792–807`): protection of `f_0` forces `|allAB ∩ Rf| ≥ M`, hence `|S'| ≤ kp`
    have hm_ge : M ≤ (allAB ∩ Rf).card := by
      let p : Fin (k + 3) := ⟨k + (0 : Fin 3).1, by omega⟩
      have hfp : Sec2Vert.ring p ∈ Rf :=
        hvTri_sub (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ p))))
      have hhp_in : hpSet p ∪ hpSet (prevP p) ⊆ Rf := fun v hv ↦
        hvTri_sub (by
          simp only [vTri, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          rcases Finset.mem_union.mp hv with h | h
          · exact .inr ⟨p, h⟩
          · exact .inr ⟨prevP p, h⟩)
      have hdVf : Disjoint (vfSqSet 0) Rf := Finset.disjoint_left.mpr fun v hv hR ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; exact hno_sq2 _ hR
      have hd1 : Disjoint (hpSet p ∪ hpSet (prevP p)) allAB :=
        Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          simp only [allAB, Finset.mem_biUnion, Finset.mem_union, asSet, bsSet,
            Finset.mem_image] at h2
          rcases h2 with ⟨_, _, (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩ <;> simp [hpSet] at h1
      have hd2 : Disjoint (allAB \ Rf) (vfSqSet 0) :=
        Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
          simp [allAB, asSet, bsSet] at h1
      have hp := hprot _ hfp
      rw [hN_fj 0, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdVf,
        Finset.union_empty,
        Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hhp_in,
        Finset.card_union_of_disjoint (hd1.mono_right Finset.inter_subset_left), hcard_hp2,
        Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdVf,
        Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hhp_in,
        Finset.empty_union, Finset.card_union_of_disjoint hd2, hcard_vfSq] at hp
      have htot := Finset.card_sdiff_add_card_inter allAB Rf
      rw [hcard_allAB] at htot; omega
    let S' : Finset (Fin n) := Finset.univ.filter fun s ↦ Sec2Vert.xs s ∈ Rf
    have hS'_card : S'.card ≤ kp := by
      let xsIn : Finset (Sec2Vert kp vec tgt) := S'.image Sec2Vert.xs
      have hxs_c : xsIn.card = S'.card :=
        Finset.card_image_of_injective _ fun a b h ↦ by cases h; rfl
      have hsub : vTri ∪ (allAB ∩ Rf) ∪ xsIn ⊆ Rf := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_inter, xsIn, S', Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with (h1 | ⟨_, h2⟩) | ⟨s, hs, rfl⟩
        · exact hvTri_sub h1
        · exact h2
        · exact hs
      have hd1 : Disjoint vTri (allAB ∩ Rf) := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        have hA := (Finset.mem_inter.mp h2).1
        simp only [allAB, Finset.mem_biUnion, Finset.mem_union, asSet, bsSet,
          Finset.mem_image] at hA
        rcases hA with ⟨_, _, (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩ <;> simp [vTri, hpSet] at h1
      have hd2 : Disjoint (vTri ∪ (allAB ∩ Rf)) xsIn := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h2
        simp [vTri, hpSet, allAB, asSet, bsSet] at h1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        hcard_vTri, hxs_c] at hle
      have hr : r = (k + 3) * N + 2 * k + 6 + M + kp := rfl
      omega
    -- Step 5 (`L808–828`): protection of each `u_i` gives `tgt i ≤ |uiA i ∩ Rf| ≤ ∑_{s ∈ S'} s(i)`
    refine ⟨S', hS'_card, fun i ↦ ?_⟩
    let p : Fin (k + 3) := ⟨i.1, by omega⟩
    have hup : Sec2Vert.ring p ∈ Rf :=
      hvTri_sub (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ p))))
    have hhp_in : hpSet p ∪ hpSet (prevP p) ⊆ Rf := fun v hv ↦
      hvTri_sub (by
        simp only [vTri, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        rcases Finset.mem_union.mp hv with h | h
        · exact .inr ⟨p, h⟩
        · exact .inr ⟨prevP p, h⟩)
    have hdVu : Disjoint (vuSqSet i) Rf := Finset.disjoint_left.mpr fun v hv hR ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; exact hno_sq2 _ hR
    have hd1 : Disjoint (hpSet p ∪ hpSet (prevP p)) (uiA i) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [uiA, Finset.mem_biUnion, Finset.mem_image] at h2
        obtain ⟨_, _, _, _, rfl⟩ := h2; simp [hpSet] at h1
    have hd2 : Disjoint (uiA i \ Rf) (vuSqSet i) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; simp [uiA] at h1
    have hp := hprot _ hup
    rw [hN_ui i, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdVu,
      Finset.union_empty,
      Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hhp_in,
      Finset.card_union_of_disjoint (hd1.mono_right Finset.inter_subset_left), hcard_hp2,
      Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdVu,
      Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hhp_in,
      Finset.empty_union, Finset.card_union_of_disjoint hd2, hcard_vuSq] at hp
    have htot := Finset.card_sdiff_add_card_inter (uiA i) Rf
    rw [hcard_uiA] at htot
    have hvu : sec2VuSize vec tgt i = 2 * N + 2 * tgt i - sec2CoordSum vec i := rfl
    have hs := hsig_lt i
    have hti_le : tgt i ≤ (uiA i ∩ Rf).card := by omega
    let uiAS' : Finset (Sec2Vert kp vec tgt) := S'.biUnion fun s ↦
      (Finset.univ.filter fun j : Fin (sec2StarSize vec s) ↦ j.1 < vec s i).image (Sec2Vert.as s)
    have hsub_S' : uiA i ∩ Rf ⊆ uiAS' := fun v hv ↦ by
      obtain ⟨hA, hR⟩ := Finset.mem_inter.mp hv
      simp only [uiA, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hA
      obtain ⟨s, j, hj, rfl⟩ := hA
      have hxs : Sec2Vert.xs s ∈ Rf := has_mem s j hR (Finset.mem_union_right _ (by simp))
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs⟩,
        Finset.mem_image_of_mem _ hj⟩
    have hcard_S' : uiAS'.card = ∑ s ∈ S', vec s i := by
      rw [Finset.card_biUnion (fun s _ s' _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ hne (by
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h; rfl))]
      simp_rw [hcard_uiA_s]
    exact hti_le.trans (hcard_S' ▸ Finset.card_le_card hsub_S')
  · rintro ⟨S', hS'_card, hS'_sum⟩
    let abPart : Finset (Sec2Vert kp vec tgt) :=
      Finset.univ.biUnion fun s : Fin n ↦ if s ∈ S' then asSet s else bsSet s
    let xsPart : Finset (Sec2Vert kp vec tgt) := S'.image Sec2Vert.xs
    let Rf : Finset (Sec2Vert kp vec tgt) := vTri ∪ abPart ∪ xsPart
    have hcard_abPart : abPart.card = M := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs <;> simp [hcard_as, hcard_bs]
      · intro s _ s' _ hne
        refine Finset.disjoint_left.mpr fun v h1 h2 ↦ hne ?_
        dsimp only at h1 h2
        split_ifs at h1 h2 <;>
          simp only [asSet, bsSet, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2 <;>
          obtain ⟨_, rfl⟩ := h1 <;> obtain ⟨_, h⟩ := h2 <;> cases h <;> rfl
    have hRf_le : Rf.card ≤ r := by
      have c1 := Finset.card_union_le (vTri ∪ abPart) xsPart
      have c2 := Finset.card_union_le vTri abPart
      have c3 : xsPart.card ≤ S'.card := Finset.card_image_le
      rw [hcard_vTri, hcard_abPart] at c2
      have hr : r = (k + 3) * N + 2 * k + 6 + M + kp := rfl
      dsimp only [Rf]; omega
    -- Membership characterizations of `Rf`
    have hmem_ring (p : Fin (k + 3)) : .ring p ∈ Rf := by simp [Rf, vTri]
    have hmem_h0 (p : Fin (k + 3)) : .h0 p ∈ Rf := by simp [Rf, vTri]
    have hmem_hp (p : Fin (k + 3)) (j : Fin N) : .hp p j ∈ Rf := by
      simp [Rf, vTri, hpSet]
    have hmem_as (s : Fin n) (j : Fin (sec2StarSize vec s)) : .as s j ∈ Rf ↔ s ∈ S' := by
      simp only [Rf, vTri, hpSet, abPart, asSet, bsSet, xsPart, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, reduceCtorEq,
        and_false, exists_false, or_false, false_or]
      constructor
      · rintro ⟨s', hs'⟩
        by_cases h : s' ∈ S'
        · simp only [h, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hs'
          obtain ⟨_, he⟩ := hs'; cases he; exact h
        · simp [h] at hs'
      · intro hs; exact ⟨s, by simp [hs]⟩
    have hmem_bs (s : Fin n) (j : Fin (sec2StarSize vec s)) : .bs s j ∈ Rf ↔ s ∉ S' := by
      simp only [Rf, vTri, hpSet, abPart, asSet, bsSet, xsPart, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, reduceCtorEq,
        and_false, exists_false, or_false, false_or]
      constructor
      · rintro ⟨s', hs'⟩
        by_cases h : s' ∈ S'
        · simp [h] at hs'
        · simp only [h, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hs'
          obtain ⟨_, he⟩ := hs'; cases he; exact h
      · intro hs; exact ⟨s, by simp [hs]⟩
    have hmem_xs (s : Fin n) : .xs s ∈ Rf ↔ s ∈ S' := by
      simp only [Rf, vTri, hpSet, abPart, asSet, bsSet, xsPart, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, reduceCtorEq,
        Sec2Vert.xs.injEq, exists_eq_right, exists_false, or_false, false_or]
      refine ⟨?_, Or.inr⟩
      rintro (⟨s', hs'⟩ | hs)
      · split_ifs at hs' <;> simp at hs'
      · exact hs
    have hnot_ys (s : Fin n) : .ys s ∉ Rf := by
      simp only [Rf, vTri, hpSet, abPart, asSet, bsSet, xsPart, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, reduceCtorEq,
        exists_false, or_false, false_or, and_false, not_exists]
      intro s'; split_ifs <;> simp
    have hnot_sq1 (x : Sec2Sq1 k) : .sq1 x ∉ Rf := by
      simp only [Rf, vTri, hpSet, abPart, asSet, bsSet, xsPart, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, reduceCtorEq,
        exists_false, or_false, false_or, and_false, not_exists]
      intro s'; split_ifs <;> simp
    have hnot_sq2 (x : Sec2Sq2 vec tgt) : .sq2 x ∉ Rf := by
      simp only [Rf, vTri, hpSet, abPart, asSet, bsSet, xsPart, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, reduceCtorEq,
        exists_false, or_false, false_or, and_false, not_exists]
      intro s'; split_ifs <;> simp
    refine ⟨(Rf : Set _), (hiff_coe Rf).mpr ⟨⟨.ring 0, hmem_ring 0⟩, fun v hv ↦ ?_⟩,
      by rwa [Set.ncard_coe_finset]⟩
    -- Check protection of every `v ∈ Rf`
    have hv_cases : (∃ p, v = .ring p) ∨ (∃ p, v = .h0 p) ∨ (∃ p j, v = .hp p j) ∨
        (∃ s ∈ S', ∃ j, v = .as s j) ∨ (∃ s, s ∉ S' ∧ ∃ j, v = .bs s j) ∨
        (∃ s ∈ S', v = .xs s) := by
      simp only [Rf, vTri, hpSet, abPart, asSet, bsSet, xsPart, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion] at hv
      rcases hv with (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, j, rfl⟩) | ⟨s, hs⟩) | ⟨s, hs, rfl⟩
      · exact .inl ⟨p, rfl⟩
      · exact .inr (.inl ⟨p, rfl⟩)
      · exact .inr (.inr (.inl ⟨p, j, rfl⟩))
      · by_cases h : s ∈ S'
        · simp only [h, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hs
          obtain ⟨j, rfl⟩ := hs; exact .inr (.inr (.inr (.inl ⟨s, h, j, rfl⟩)))
        · simp only [h, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hs
          obtain ⟨j, rfl⟩ := hs; exact .inr (.inr (.inr (.inr (.inl ⟨s, h, j, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨s, hs, rfl⟩))))
    rcases hv_cases with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, j, rfl⟩ |
      ⟨s, hs, j, rfl⟩ | ⟨s, hns, j, rfl⟩ | ⟨s, hs, rfl⟩
    · -- Case `v = .ring p`: either `u_i ∈ U` (`L713–733`) or `f_j ∈ F` (`L737–741`)
      by_cases hlt : p.1 < k
      · let i : Fin k := ⟨p.1, hlt⟩
        let inA : Finset (Sec2Vert kp vec tgt) := S'.biUnion fun s ↦
          (Finset.univ.filter fun j : Fin (sec2StarSize vec s) ↦ j.1 < vec s i).image
            (Sec2Vert.as s)
        let outA : Finset (Sec2Vert kp vec tgt) := (Finset.univ \ S').biUnion fun s ↦
          (Finset.univ.filter fun j : Fin (sec2StarSize vec s) ↦ j.1 < vec s i).image
            (Sec2Vert.as s)
        have hui_split : uiA i = inA ∪ outA := by
          ext w; simp only [uiA, inA, outA, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_univ, Finset.mem_sdiff, true_and]
          exact ⟨fun ⟨s, hw⟩ ↦ if h : s ∈ S' then .inl ⟨s, h, hw⟩ else .inr ⟨s, h, hw⟩,
            fun h ↦ h.elim (fun ⟨s, _, hw⟩ ↦ ⟨s, hw⟩) (fun ⟨s, _, hw⟩ ↦ ⟨s, hw⟩)⟩
        have hin_c : inA.card = ∑ s ∈ S', vec s i := by
          rw [Finset.card_biUnion (fun a _ b _ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦ hne (by
            simp only [Finset.mem_image] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h; rfl))]
          simp_rw [hcard_uiA_s]
        have hout_c : outA.card = sec2CoordSum vec i - ∑ s ∈ S', vec s i := by
          have hd : Disjoint inA outA := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            simp only [inA, outA, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_image] at h1 h2
            obtain ⟨a, ha, _, _, rfl⟩ := h1; obtain ⟨b, ⟨_, hnb⟩, _, _, he⟩ := h2
            cases he; exact hnb ha
          have hc := congrArg Finset.card hui_split
          rw [hcard_uiA, Finset.card_union_of_disjoint hd, hin_c] at hc; omega
        refine hprot_of_split ((hpSet p ∪ hpSet (prevP p)) ∪ inA) (outA ∪ vuSqSet i)
          (by rw [show p = ⟨i.1, by omega⟩ from rfl, hN_ui i, hui_split]; ext; simp)
          (fun w hw ↦ by
            simp only [Finset.mem_union, hpSet, inA, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_univ, true_and] at hw
            rcases hw with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨s, hs, j, _, rfl⟩
            · exact hmem_hp _ j
            · exact hmem_hp _ j
            · exact (hmem_as s j).mpr hs)
          (Finset.disjoint_left.mpr fun w hw hR ↦ by
            simp only [Finset.mem_union, outA, vuSqSet, Finset.mem_biUnion, Finset.mem_sdiff,
              Finset.mem_image, Finset.mem_univ, true_and] at hw
            rcases hw with ⟨s, hns, j, _, rfl⟩ | ⟨j, rfl⟩
            · exact hns ((hmem_as s j).mp hR)
            · exact hnot_sq2 _ hR)
          ?_
        have hd1 : Disjoint (hpSet p ∪ hpSet (prevP p)) inA :=
          Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            simp only [inA, Finset.mem_biUnion, Finset.mem_image] at h2
            obtain ⟨_, _, _, _, rfl⟩ := h2; simp [hpSet] at h1
        have hd2 : Disjoint outA (vuSqSet i) :=
          Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; simp [outA] at h1
        rw [Finset.card_union_of_disjoint hd1, hcard_hp2, hin_c,
          Finset.card_union_of_disjoint hd2, hout_c, hcard_vuSq]
        have hvu : sec2VuSize vec tgt i = 2 * N + 2 * tgt i - sec2CoordSum vec i := rfl
        have hle_sum : ∑ s ∈ S', vec s i ≤ sec2CoordSum vec i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ S')
        have hgi := hS'_sum i
        have hs := hsig_lt i
        omega
      · let f : Fin 3 := ⟨p.1 - k, by omega⟩
        have hpeq : p = ⟨k + f.1, by omega⟩ := Fin.ext (by dsimp [f]; omega)
        let outAB : Finset (Sec2Vert kp vec tgt) :=
          Finset.univ.biUnion fun s : Fin n ↦ if s ∈ S' then bsSet s else asSet s
        have hab_split : allAB = abPart ∪ outAB := by
          ext w; simp only [allAB, abPart, outAB, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, h1 | h2⟩
            · exact if h : s ∈ S' then .inl ⟨s, by simp [h, h1]⟩ else .inr ⟨s, by simp [h, h1]⟩
            · exact if h : s ∈ S' then .inr ⟨s, by simp [h, h2]⟩ else .inl ⟨s, by simp [h, h2]⟩
          · rintro (⟨s, h⟩ | ⟨s, h⟩) <;> refine ⟨s, ?_⟩ <;> split_ifs at h <;> simp [h]
        have houtAB_c : outAB.card = M := by
          have hd : Disjoint abPart outAB := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            simp only [abPart, outAB, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1 h2
            obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
            by_cases h : a = b
            · subst h; split_ifs at ha hb <;>
                (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
                 obtain ⟨_, _, he⟩ := Finset.mem_image.mp hb; cases he)
            · apply h
              by_cases ha' : a ∈ S' <;> by_cases hb' : b ∈ S' <;>
                simp only [ha', hb', ↓reduceIte, asSet, bsSet, Finset.mem_image, Finset.mem_univ,
                  true_and] at ha hb <;>
                obtain ⟨_, rfl⟩ := ha <;> obtain ⟨_, he⟩ := hb
              · cases he
              · exact (Sec2Vert.as.inj he).1.symm
              · exact (Sec2Vert.bs.inj he).1.symm
              · cases he
          have hc := congrArg Finset.card hab_split
          rw [hcard_allAB, Finset.card_union_of_disjoint hd, hcard_abPart] at hc; omega
        rw [hpeq]
        refine hprot_of_split ((hpSet ⟨k + f.1, by omega⟩ ∪ hpSet (prevP ⟨k + f.1, by omega⟩)) ∪
            abPart) (outAB ∪ vfSqSet f)
          (by rw [hN_fj f, hab_split]; ext; simp)
          (fun w hw ↦ by
            simp only [Finset.mem_union] at hw
            rcases hw with (h1 | h2) | h3
            · simp only [hpSet, Finset.mem_image, Finset.mem_univ, true_and] at h1
              obtain ⟨j, rfl⟩ := h1; exact hmem_hp _ j
            · simp only [hpSet, Finset.mem_image, Finset.mem_univ, true_and] at h2
              obtain ⟨j, rfl⟩ := h2; exact hmem_hp _ j
            · simp [Rf, h3])
          (Finset.disjoint_left.mpr fun w hw hR ↦ by
            rcases Finset.mem_union.mp hw with h1 | h2
            · simp only [outAB, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
              obtain ⟨s, hs⟩ := h1
              by_cases h : s ∈ S'
              · simp only [h, ↓reduceIte, bsSet, Finset.mem_image, Finset.mem_univ,
                  true_and] at hs
                obtain ⟨j, rfl⟩ := hs; exact ((hmem_bs s j).mp hR) h
              · simp only [h, ↓reduceIte, asSet, Finset.mem_image, Finset.mem_univ,
                  true_and] at hs
                obtain ⟨j, rfl⟩ := hs; exact h ((hmem_as s j).mp hR)
            · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; exact hnot_sq2 _ hR)
          ?_
        have hd1 : Disjoint (hpSet ⟨k + f.1, by omega⟩ ∪ hpSet (prevP ⟨k + f.1, by omega⟩))
            abPart :=
          Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            simp only [abPart, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
            obtain ⟨s, hs⟩ := h2
            split_ifs at hs <;> (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; simp [hpSet] at h1)
        have hd2 : Disjoint outAB (vfSqSet f) :=
          Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
            simp only [outAB, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
            obtain ⟨s, hs⟩ := h1; split_ifs at hs <;> simp [asSet, bsSet] at hs
        rw [Finset.card_union_of_disjoint hd1, hcard_hp2, hcard_abPart,
          Finset.card_union_of_disjoint hd2, houtAB_c, hcard_vfSq]; omega
    · -- Case `v = .h0 p`
      refine hprot_of_split (hpSet p) (vpSqSet p) (hN_h0 p)
        (fun w hw ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hmem_hp p j)
        (Finset.disjoint_left.mpr fun w hw hR ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hnot_sq2 _ hR)
        (by rw [hcard_hp, hcard_vpSq]; omega)
    · -- Case `v = .hp p j`
      refine hprot_of_split {.ring p, .ring (nextP p), .h0 p} hSqSet (hN_hp p j)
        (fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hmem_ring p
          · exact hmem_ring _
          · exact hmem_h0 p)
        (Finset.disjoint_left.mpr fun w hw hR ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw; exact hnot_sq1 _ hR)
        (by
          rw [hcard_hSq, Finset.card_insert_of_notMem (by simp [(hnext_ne p).symm]),
            Finset.card_pair (by simp)]; omega)
    · -- Case `v = .as s j` (`s ∈ S'`, `L735–736`)
      refine hprot_of_split (asGood s j) (asBad s j) (hN_as s j)
        (fun w hw ↦ by
          simp only [asGood, fSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton] at hw
          rcases hw with (⟨i, _, rfl⟩ | ⟨f, rfl⟩) | rfl
          · exact hmem_ring _
          · exact hmem_ring _
          · exact (hmem_xs s).mpr hs)
        (Finset.disjoint_left.mpr fun w hw hR ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw; exact hnot_sq1 _ hR)
        (by rw [hcard_asGood, hcard_asBad])
    · -- Case `v = .bs s j` (`s ∉ S'`)
      refine hprot_of_split fSet {.ys s}
        (by rw [hN_bs s j, Finset.union_comm, Finset.singleton_union])
        (fun w hw ↦ by obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw; exact hmem_ring _)
        (by simp [hnot_ys s])
        (by rw [hcard_fSet, Finset.card_singleton]; omega)
    · -- Case `v = .xs s` (`s ∈ S'`)
      refine hprot_of_split (asSet s) ∅ (by rw [hN_xs s, Finset.union_empty])
        (fun w hw ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact (hmem_as s j).mpr hs)
        (Finset.disjoint_empty_left _) (by simp)


end Papers.arxiv_2111_05545
