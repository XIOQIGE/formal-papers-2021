module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Strong and Weighted
   Matchings in Inhomogenous Random Graphs", arXiv:2108.07650 (v1),
   https://arxiv.org/abs/2108.07650, DOI: https://doi.org/10.1214/21-ecp408. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Balls
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2108_07650.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2108_07650.AppendixLemmas

/-!
# Iterative BFS Exploration and Upper Bound for Random Graphs (`arXiv:2108.07650v1`)

Formalizes the deterministic breadth-first sphere exploration and the upper-bound half of
Theorem 2 (Eq. (3.4)) in Section 3 of Ghurumuruhan Ganesan
(*"Strong and Weighted Matchings in Inhomogenous Random Graphs"*, `arXiv:2108.07650v1`):

1. **Deterministic BFS spheres and sub-steps (`S_i`, `𝒩_l`, `𝒯_l`)**:
   defines `sphereFinset`, `exploreBall`, and `exploreNew`, proves sphere disjointness, the
   ball-sphere decomposition `closedBallFinset = ⋃_{i ≤ r} sphereFinset`, and the step-by-step
   reconstruction of `closedBallFinset G v₀ (i + 1)` and `sphereFinset G v₀ (i + 1)` from
   `exploreNew` increments.
2. **Coordinate-disjointness and exponential neighborhood-growth bound**:
   proves graph-locality of BFS spheres and sub-steps on `edgeIndicatorGraph`, applies finite-set
   independence (`iIndepFun.indepFun_finset₀`) and multiplicative Chernoff bounds to grow
   spheres across `kHalf k` steps, and union-bounds over all root vertices.
3. **Random-graph strong matching upper bound (Theorem 2)**:
   combines the uniform ball-size lower bound with `strongMatching_ballPacking_upper_bound` to
   establish `ν_k(G) ≤ D₂ * n ^ (1 - k₁ * (1 - β + δ_low))` with exponential high probability,
   together with the asymptotic helper `exists_sub_exp_le_div_rpow`.

## Main declarations

- `Papers.arxiv_2108_07650.sphereFinset`
- `Papers.arxiv_2108_07650.exploreBall`
- `Papers.arxiv_2108_07650.exploreNew`
- `Papers.arxiv_2108_07650.exists_sub_exp_le_div_rpow`
- `Papers.arxiv_2108_07650.randomGraph_strongMatchingNum_upper_bound`

## Source correspondence

Corresponds to `str_match_ecp_fin.tex` (`arXiv:2108.07650v1`):
- Section 3 upper bound of Theorem 2 (Eq. (3.4), lines 313--327)
- Proof of the upper bound in Eq. (3.4) (lines 445--516)

## Formalization notes

None for the upper-bound exploration argument.
-/

public section

namespace Papers.arxiv_2108_07650

open MeasureTheory ProbabilityTheory Real Topology

/-! ### 1. Deterministic BFS Spheres and Iterative Sub-Steps -/

section DeterministicBFS

private noncomputable def enumFinset {V : Type*} (v₀ : V) (A : Finset V) (l : ℕ) : V :=
  if h : l < A.card then (A.equivFin.symm ⟨l, h⟩).1 else v₀

private lemma enumFinset_mem {V : Type*} {v₀ : V} {A : Finset V} {l : ℕ} (hl : l < A.card) :
    enumFinset v₀ A l ∈ A := by
  unfold enumFinset
  split_ifs
  exact (A.equivFin.symm ⟨l, hl⟩).2

private lemma exists_enumFinset_eq {V : Type*} {v₀ : V} {A : Finset V} {w : V} (hw : w ∈ A) :
    ∃ l < A.card, enumFinset v₀ A l = w := by
  refine ⟨(A.equivFin ⟨w, hw⟩).1, (A.equivFin ⟨w, hw⟩).2, ?_⟩
  unfold enumFinset
  split_ifs with h
  · have heq : (⟨(A.equivFin ⟨w, hw⟩).1, h⟩ : Fin A.card) = A.equivFin ⟨w, hw⟩ := rfl
    rw [heq, A.equivFin.symm_apply_apply]
  · exact absurd (A.equivFin ⟨w, hw⟩).2 h

private lemma enumFinset_injOn {V : Type*} {v₀ : V} {A : Finset V} {l₁ l₂ : ℕ}
    (h1 : l₁ < A.card) (h2 : l₂ < A.card)
    (heq : enumFinset v₀ A l₁ = enumFinset v₀ A l₂) : l₁ = l₂ := by
  unfold enumFinset at heq
  split_ifs at heq
  exact congrArg Fin.val (A.equivFin.symm.injective (Subtype.ext heq))

variable {V : Type*} [Fintype V]

/-- The BFS sphere `S_i(v₀) = {w ∈ V | G.edist v₀ w = i}` at exact distance `i` from `v₀`. -/
noncomputable def sphereFinset (G : SimpleGraph V) (v₀ : V) (i : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ G.edist v₀ w = i

@[simp]
theorem mem_sphereFinset {G : SimpleGraph V} {v₀ w : V} {i : ℕ} :
    w ∈ sphereFinset G v₀ i ↔ G.edist v₀ w = i := by
  classical simp [sphereFinset]

@[simp]
theorem sphereFinset_zero (G : SimpleGraph V) (v₀ : V) :
    sphereFinset G v₀ 0 = {v₀} := by
  ext w
  rw [mem_sphereFinset, Finset.mem_singleton, Nat.cast_zero,
    SimpleGraph.edist_eq_zero_iff, eq_comm]

/-- Distinct BFS spheres around the same center are disjoint. -/
theorem sphereFinset_disjoint_of_ne {G : SimpleGraph V} {v₀ : V} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (sphereFinset G v₀ i) (sphereFinset G v₀ j) := by
  rw [Finset.disjoint_left]
  intro w hwi hwj
  rw [mem_sphereFinset] at hwi hwj
  exact hij (Nat.cast_injective (hwi.symm.trans hwj))

/-- The family `i ↦ sphereFinset G v₀ i` is pairwise disjoint. -/
theorem pairwiseDisjoint_sphereFinset (G : SimpleGraph V) (v₀ : V) :
    Pairwise (Function.onFun Disjoint (sphereFinset G v₀)) :=
  fun _ _ hij ↦ sphereFinset_disjoint_of_ne hij

/-- The closed ball of radius `r` is the disjoint union of the spheres of radii `0, …, r`. -/
theorem closedBallFinset_eq_biUnion_sphereFinset [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (r : ℕ) :
    G.closedBallFinset v₀ r = (Finset.range (r + 1)).biUnion (sphereFinset G v₀) := by
  ext w
  simp only [SimpleGraph.mem_closedBallFinset, Finset.mem_biUnion, Finset.mem_range,
    mem_sphereFinset]
  constructor
  · intro hw
    have hne : G.edist v₀ w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hw
    refine ⟨(G.edist v₀ w).toNat, ?_, (ENat.natCast_toNat hne).symm⟩
    have hle : ((G.edist v₀ w).toNat : ℕ∞) ≤ r := by rwa [ENat.natCast_toNat hne]
    exact Nat.lt_succ_of_le (Nat.cast_le.mp hle)
  · rintro ⟨i, hi, heq⟩
    exact heq ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi)

/-- Cardinality decomposition `|B_r(v₀)| = ∑_{i ≤ r} |S_i(v₀)|`. -/
theorem card_closedBallFinset_eq_sum_sphereFinset (G : SimpleGraph V) (v₀ : V) (r : ℕ) :
    (G.closedBallFinset v₀ r).card = ∑ i ∈ Finset.range (r + 1), (sphereFinset G v₀ i).card := by
  classical
  rw [closedBallFinset_eq_biUnion_sphereFinset, Finset.card_biUnion]
  exact fun i _ j _ hij ↦ sphereFinset_disjoint_of_ne hij

/-- Every sphere `S_i(v₀)` satisfies `|S_i(v₀)| ≤ |B_i(v₀)|`. -/
theorem card_sphereFinset_le_card_closedBallFinset (G : SimpleGraph V) (v₀ : V) (i : ℕ) :
    (sphereFinset G v₀ i).card ≤ (G.closedBallFinset v₀ i).card := by
  rw [card_closedBallFinset_eq_sum_sphereFinset]
  exact Finset.single_le_sum (f := fun j ↦ (sphereFinset G v₀ j).card)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self i))

private lemma edist_eq_coe_iff_le_and_not_le {a : ℕ∞} {s : ℕ} :
    a = ((s + 1 : ℕ) : ℕ∞) ↔ a ≤ ((s + 1 : ℕ) : ℕ∞) ∧ ¬ a ≤ (s : ℕ∞) := by
  constructor
  · rintro rfl
    simp only [le_refl, not_le, true_and]
    exact_mod_cast Nat.lt_succ_self s
  · rintro ⟨hle, hnot⟩
    have hne : a ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    lift a to ℕ using hne
    simp only [Nat.cast_le, Nat.cast_inj] at hle hnot ⊢
    omega

/-- One-step characterization of `G.closedBallFinset v₀ (i + 1)` from `B_i(v₀)` and `S_i(v₀)`. -/
theorem mem_closedBallFinset_succ_iff {G : SimpleGraph V} {v₀ w : V} {i : ℕ} :
    w ∈ G.closedBallFinset v₀ (i + 1) ↔
      w ∈ G.closedBallFinset v₀ i ∨ ∃ y ∈ sphereFinset G v₀ i, G.Adj y w := by
  simp only [SimpleGraph.mem_closedBallFinset, mem_sphereFinset]
  constructor
  · intro hw
    by_cases hle : G.edist v₀ w ≤ i
    · exact Or.inl hle
    · right
      have heq_nat : G.edist v₀ w = ((i + 1 : ℕ) : ℕ∞) :=
        edist_eq_coe_iff_le_and_not_le.mpr ⟨hw, hle⟩
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe heq_nat
      have hp_ne : ¬ p.Nil := fun hnil ↦ by
        have h0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
        rw [h0] at hp
        omega
      refine ⟨p.penultimate, ?_, p.adj_penultimate hp_ne⟩
      have hle_pen : G.edist v₀ p.penultimate ≤ i := by
        have hdl : p.dropLast.length = i := by rw [SimpleGraph.Walk.length_dropLast, hp]; omega
        exact p.dropLast.edist_le.trans (by rw [hdl])
      refine le_antisymm hle_pen ?_
      by_contra hlt_pen
      push Not at hlt_pen
      have hpen_ne : G.edist v₀ p.penultimate ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top i) hle_pen
      have hpen_lt : (G.edist v₀ p.penultimate).toNat < i := by
        have : ((G.edist v₀ p.penultimate).toNat : ℕ∞) < (i : ℕ∞) := by
          rwa [ENat.natCast_toNat hpen_ne]
        exact Nat.cast_lt.mp this
      have htri := G.edist_triangle (u := v₀) (v := p.penultimate) (w := w)
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr (p.adj_penultimate hp_ne),
        ← ENat.natCast_toNat hpen_ne, heq_nat] at htri
      have hnat : i + 1 ≤ (G.edist v₀ p.penultimate).toNat + 1 := by exact_mod_cast htri
      omega
  · rintro (hle | ⟨y, hy, hadj⟩)
    · exact hle.trans (Nat.cast_le.mpr (Nat.le_succ i))
    · calc G.edist v₀ w ≤ G.edist v₀ y + G.edist y w := G.edist_triangle
        _ = (i : ℕ∞) + 1 := by rw [hy, SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
        _ = ((i + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Explored vertex set `𝒯_l` after expanding vertices `u 0, …, u (l - 1)` from `T₀`. -/
noncomputable def exploreBall (G : SimpleGraph V) (T₀ : Finset V) (u : ℕ → V) : ℕ → Finset V
  | 0 => T₀
  | l + 1 => by
      classical
      exact exploreBall G T₀ u l ∪ Finset.univ.filter fun w ↦ G.Adj (u l) w

/-- Newly discovered neighbors `𝒩_l` of `u l` outside `exploreBall G T₀ u l`. -/
noncomputable def exploreNew (G : SimpleGraph V) (T₀ : Finset V) (u : ℕ → V) (l : ℕ) :
    Finset V := by
  classical
  exact (Finset.univ.filter fun w ↦ G.Adj (u l) w) \ exploreBall G T₀ u l

@[simp]
theorem exploreBall_zero (G : SimpleGraph V) (T₀ : Finset V) (u : ℕ → V) :
    exploreBall G T₀ u 0 = T₀ := by
  unfold exploreBall
  rfl

theorem mem_exploreNew {G : SimpleGraph V} {T₀ : Finset V} {u : ℕ → V} {l : ℕ} {w : V} :
    w ∈ exploreNew G T₀ u l ↔ G.Adj (u l) w ∧ w ∉ exploreBall G T₀ u l := by
  classical
  unfold exploreNew
  simp

theorem mem_exploreBall {G : SimpleGraph V} {T₀ : Finset V} {u : ℕ → V} {l : ℕ} {w : V} :
    w ∈ exploreBall G T₀ u l ↔ w ∈ T₀ ∨ ∃ m < l, G.Adj (u m) w := by
  induction l with
  | zero => simp
  | succ l ih =>
    classical
    unfold exploreBall
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ih,
      Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, or_assoc]

theorem exploreBall_succ [DecidableEq V] (G : SimpleGraph V) (T₀ : Finset V) (u : ℕ → V)
    (l : ℕ) :
    exploreBall G T₀ u (l + 1) = exploreBall G T₀ u l ∪ exploreNew G T₀ u l := by
  ext w
  simp only [Finset.mem_union, mem_exploreBall, mem_exploreNew, Nat.lt_succ_iff_lt_or_eq,
    or_and_right, exists_or, exists_eq_left]
  by_cases h : w ∈ T₀
  · simp [h]
  · by_cases h' : ∃ x < l, G.Adj (u x) w <;> simp [h, h']

theorem disjoint_exploreBall_exploreNew (G : SimpleGraph V) (T₀ : Finset V) (u : ℕ → V)
    (l : ℕ) :
    Disjoint (exploreBall G T₀ u l) (exploreNew G T₀ u l) :=
  Finset.disjoint_left.mpr fun _ hw1 hw2 ↦ (mem_exploreNew.mp hw2).2 hw1

theorem card_exploreBall_succ (G : SimpleGraph V) (T₀ : Finset V) (u : ℕ → V) (l : ℕ) :
    (exploreBall G T₀ u (l + 1)).card =
      (exploreBall G T₀ u l).card + (exploreNew G T₀ u l).card := by
  classical
  rw [exploreBall_succ, Finset.card_union_of_disjoint (disjoint_exploreBall_exploreNew G T₀ u l)]

theorem card_exploreBall_eq (G : SimpleGraph V) (T₀ : Finset V) (u : ℕ → V) (l : ℕ) :
    (exploreBall G T₀ u l).card = T₀.card + ∑ m ∈ Finset.range l, (exploreNew G T₀ u m).card := by
  induction l with
  | zero => simp
  | succ l ih => rw [card_exploreBall_succ, Finset.sum_range_succ, ih, add_assoc]

theorem exploreBall_eq_biUnion_exploreNew [DecidableEq V] (G : SimpleGraph V) (T₀ : Finset V)
    (u : ℕ → V) (l : ℕ) :
    exploreBall G T₀ u l = T₀ ∪ (Finset.range l).biUnion (exploreNew G T₀ u) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [exploreBall_succ, ih, Finset.range_add_one, Finset.biUnion_insert]
    ext w
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    by_cases h : w ∈ exploreNew G T₀ u l <;> simp [h]

/-- When `u 0, …, u (L - 1)` enumerates `S_i(v₀)`, `exploreBall` recovers `B_{i+1}(v₀)`. -/
theorem exploreBall_eq_closedBallFinset (G : SimpleGraph V) (v₀ : V) (i L : ℕ) (u : ℕ → V)
    (hu_mem : ∀ l < L, u l ∈ sphereFinset G v₀ i)
    (hu_cov : ∀ w ∈ sphereFinset G v₀ i, ∃ l < L, u l = w) :
    exploreBall G (G.closedBallFinset v₀ i) u L = G.closedBallFinset v₀ (i + 1) := by
  ext w
  rw [mem_exploreBall, mem_closedBallFinset_succ_iff]
  constructor
  · rintro (h0 | ⟨m, hm, hadj⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨u m, hu_mem m hm, hadj⟩
  · rintro (h0 | ⟨y, hy, hadj⟩)
    · exact Or.inl h0
    · obtain ⟨l, hl, rfl⟩ := hu_cov y hy
      exact Or.inr ⟨l, hl, hadj⟩

/-- The sum of newly explored neighbor counts across `S_i(v₀)` equals `|S_{i+1}(v₀)|`. -/
theorem sum_card_exploreNew_eq_card_sphereFinset (G : SimpleGraph V) (v₀ : V) (i L : ℕ)
    (u : ℕ → V)
    (hu_mem : ∀ l < L, u l ∈ sphereFinset G v₀ i)
    (hu_cov : ∀ w ∈ sphereFinset G v₀ i, ∃ l < L, u l = w) :
    ∑ l ∈ Finset.range L, (exploreNew G (G.closedBallFinset v₀ i) u l).card =
      (sphereFinset G v₀ (i + 1)).card := by
  have h1 := card_exploreBall_eq G (G.closedBallFinset v₀ i) u L
  rw [exploreBall_eq_closedBallFinset G v₀ i L u hu_mem hu_cov] at h1
  have h2 := card_closedBallFinset_eq_sum_sphereFinset G v₀ (i + 1)
  rw [Finset.sum_range_succ, ← card_closedBallFinset_eq_sum_sphereFinset G v₀ i] at h2
  omega

end DeterministicBFS

/-! ### 2. Graph Locality and Coordinate-Disjoint Exploration -/

section GraphLocality

private noncomputable def prevExplored {V : Type*} (i l : ℕ) (A : Fin (i + 1) → Finset V)
    (N : Fin l → Finset V) : Finset V := by
  classical
  exact Finset.univ.biUnion A ∪ Finset.univ.biUnion N

private lemma mem_prevExplored {V : Type*} {i l : ℕ} {A : Fin (i + 1) → Finset V}
    {N : Fin l → Finset V} {w : V} :
    w ∈ prevExplored i l A N ↔ (∃ r : Fin (i + 1), w ∈ A r) ∨ ∃ m : Fin l, w ∈ N m := by
  classical simp [prevExplored]

variable {V : Type*} [Fintype V]

private lemma sphereFinset_eq_of_agree_prev (v₀ : V) (i : ℕ) (A : Fin (i + 1) → Finset V)
    {x x' : (⊤ : SimpleGraph V).edgeSet → ℕ}
    (hx : ∀ r : Fin (i + 1), sphereFinset (edgeIndicatorGraph x) v₀ r.1 = A r)
    (hagree : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      (∃ r : Fin i, ∃ z ∈ A r.castSucc, z ∈ e.1) → x e = x' e) :
    ∀ r : Fin (i + 1), sphereFinset (edgeIndicatorGraph x') v₀ r.1 = A r := by
  let G := edgeIndicatorGraph x
  let G' := edgeIndicatorGraph x'
  have hed : ∀ m : ℕ, m ≤ i → ∀ w : V, G'.edist v₀ w ≤ m ↔ G.edist v₀ w ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm w
      cases m with
      | zero => simp
      | succ m =>
        have ihm := ih m (Nat.lt_succ_self m) (Nat.le_of_succ_le hm)
        have hsph : ∀ y : V, G'.edist v₀ y = (m : ℕ∞) ↔ G.edist v₀ y = (m : ℕ∞) := fun y ↦ by
          cases m with
          | zero => simpa only [Nat.cast_zero, nonpos_iff_eq_zero] using ihm y
          | succ s =>
            have ihs := ih s (by omega) (by omega)
            rw [edist_eq_coe_iff_le_and_not_le, edist_eq_coe_iff_le_and_not_le, ihm y, ihs y]
        have hadj : ∀ y : V, G.edist v₀ y = (m : ℕ∞) → (G'.Adj y w ↔ G.Adj y w) := by
          intro y hy
          by_cases hyw : y = w
          · subst hyw; simp [G', G]
          · have hm_lt : m < i := Nat.lt_of_succ_le hm
            have hyA : y ∈ A ⟨m, hm_lt.trans (Nat.lt_succ_self i)⟩ := by
              rw [← hx ⟨m, hm_lt.trans (Nat.lt_succ_self i)⟩, mem_sphereFinset]; exact hy
            have heq := hagree ⟨s(y, w), hyw⟩ ⟨⟨m, hm_lt⟩, y, hyA, Sym2.mem_mk_left y w⟩
            simp only [G', G, edgeIndicatorGraph_adj]
            exact ⟨fun ⟨h, hv⟩ ↦ ⟨h, heq.trans hv⟩, fun ⟨h, hv⟩ ↦ ⟨h, heq.symm.trans hv⟩⟩
        rw [← SimpleGraph.mem_closedBallFinset, mem_closedBallFinset_succ_iff,
          ← SimpleGraph.mem_closedBallFinset, mem_closedBallFinset_succ_iff]
        simp only [SimpleGraph.mem_closedBallFinset, mem_sphereFinset, ihm]
        constructor
        · rintro (h | ⟨y, hy, hyw⟩)
          · exact Or.inl h
          · have hy' := (hsph y).mp hy
            exact Or.inr ⟨y, hy', (hadj y hy').mp hyw⟩
        · rintro (h | ⟨y, hy, hyw⟩)
          · exact Or.inl h
          · exact Or.inr ⟨y, (hsph y).mpr hy, (hadj y hy).mpr hyw⟩
  intro r
  ext w
  rw [← hx r, mem_sphereFinset, mem_sphereFinset]
  cases hr : r.1 with
  | zero => simpa only [Nat.cast_zero, nonpos_iff_eq_zero] using hed 0 (Nat.zero_le i) w
  | succ s =>
    rw [edist_eq_coe_iff_le_and_not_le, edist_eq_coe_iff_le_and_not_le,
      hed (s + 1) (hr ▸ Nat.le_of_lt_succ r.isLt) w, hed s (by omega) w]

private noncomputable def activeEdges (v₀ : V) (i l : ℕ) (A : Fin (i + 1) → Finset V)
    (N : Fin l → Finset V) : Finset (⊤ : SimpleGraph V).edgeSet := by
  classical
  let _ : Fintype (⊤ : SimpleGraph V).edgeSet := Fintype.ofFinite _
  exact Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦
    ∃ w : V, w ∉ prevExplored i l A N ∧ e.1 = s(enumFinset v₀ (A (Fin.last i)) l, w)

private lemma mem_activeEdges {v₀ : V} {i l : ℕ} {A : Fin (i + 1) → Finset V}
    {N : Fin l → Finset V} {e : (⊤ : SimpleGraph V).edgeSet} :
    e ∈ activeEdges v₀ i l A N ↔
      ∃ w : V, w ∉ prevExplored i l A N ∧ e.1 = s(enumFinset v₀ (A (Fin.last i)) l, w) := by
  classical simp [activeEdges]

private noncomputable def bfsHist (v₀ : V) (i l : ℕ)
    (x : (⊤ : SimpleGraph V).edgeSet → ℕ) :
    (Fin (i + 1) → Finset V) × (Fin l → Finset V) :=
  let G := edgeIndicatorGraph x
  let A : Fin (i + 1) → Finset V := fun r ↦ sphereFinset G v₀ r.1
  let T₀ := G.closedBallFinset v₀ i
  let u := enumFinset v₀ (A (Fin.last i))
  (A, fun m ↦ exploreNew G T₀ u m.1)

private lemma bfsHist_fst {v₀ : V} {i l : ℕ} {A : Fin (i + 1) → Finset V}
    {N : Fin l → Finset V} {x : (⊤ : SimpleGraph V).edgeSet → ℕ}
    (hx : bfsHist v₀ i l x = (A, N)) (r : Fin (i + 1)) :
    sphereFinset (edgeIndicatorGraph x) v₀ r.1 = A r :=
  congrFun (congrArg Prod.fst hx) r

private lemma bfsHist_snd {v₀ : V} {i l : ℕ} {A : Fin (i + 1) → Finset V}
    {N : Fin l → Finset V} {x : (⊤ : SimpleGraph V).edgeSet → ℕ}
    (hx : bfsHist v₀ i l x = (A, N)) (m : Fin l) :
    exploreNew (edgeIndicatorGraph x) ((edgeIndicatorGraph x).closedBallFinset v₀ i)
      (enumFinset v₀ (A (Fin.last i))) m.1 = N m := by
  have hfst : sphereFinset (edgeIndicatorGraph x) v₀ i = A (Fin.last i) :=
    bfsHist_fst hx (Fin.last i)
  have hsnd := congrFun (congrArg Prod.snd hx) m
  dsimp only [bfsHist] at hsnd
  rwa [show (Fin.last i).1 = i from rfl, hfst] at hsnd

private lemma bfsHist_eq_of_agree_compl (v₀ : V) (i l : ℕ)
    {A : Fin (i + 1) → Finset V} {N : Fin l → Finset V}
    (hl : l < (A (Fin.last i)).card) {x x' : (⊤ : SimpleGraph V).edgeSet → ℕ}
    (hx : bfsHist v₀ i l x = (A, N))
    (hagree : ∀ e ∉ activeEdges v₀ i l A N, x e = x' e) :
    bfsHist v₀ i l x' = (A, N) := by
  have hxA := bfsHist_fst hx
  have hxN := bfsHist_snd hx
  have hprev_disj : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      (∃ r : Fin i, ∃ z ∈ A r.castSucc, z ∈ e.1) → e ∉ activeEdges v₀ i l A N := by
    intro e ⟨r, z, hzA, hze⟩ he
    obtain ⟨w, hw_not, he_eq⟩ := mem_activeEdges.mp he
    rw [he_eq, Sym2.mem_iff] at hze
    rcases hze with hzu | rfl
    · have hz' : z ∈ sphereFinset (edgeIndicatorGraph x) v₀ r.castSucc.1 :=
        (hxA r.castSucc).symm ▸ hzA
      have hu' : z ∈ sphereFinset (edgeIndicatorGraph x) v₀ (Fin.last i).1 :=
        hzu ▸ (hxA (Fin.last i)).symm ▸ enumFinset_mem hl
      exact (Finset.disjoint_left.mp (sphereFinset_disjoint_of_ne (Nat.ne_of_lt r.isLt)) hz') hu'
    · exact hw_not (mem_prevExplored.mpr (Or.inl ⟨r.castSucc, hzA⟩))
  have hx'A := sphereFinset_eq_of_agree_prev v₀ i A hxA fun e he ↦ hagree e (hprev_disj e he)
  have hball0 : (edgeIndicatorGraph x').closedBallFinset v₀ i =
      (edgeIndicatorGraph x).closedBallFinset v₀ i := by
    classical
    rw [closedBallFinset_eq_biUnion_sphereFinset, closedBallFinset_eq_biUnion_sphereFinset]
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, (hxA ⟨r, hr⟩).symm ▸ (hx'A ⟨r, hr⟩) ▸ hw⟩,
      fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, (hx'A ⟨r, hr⟩).symm ▸ (hxA ⟨r, hr⟩) ▸ hw⟩⟩
  let T₀ := (edgeIndicatorGraph x).closedBallFinset v₀ i
  let u := enumFinset v₀ (A (Fin.last i))
  have hstep : ∀ m ≤ l,
      exploreBall (edgeIndicatorGraph x') T₀ u m = exploreBall (edgeIndicatorGraph x) T₀ u m ∧
      ∀ m' < m, exploreNew (edgeIndicatorGraph x') T₀ u m' =
        exploreNew (edgeIndicatorGraph x) T₀ u m' := by
    intro m
    induction m with
    | zero => intro _; exact ⟨rfl, fun _ hm' ↦ absurd hm' (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih_ball, ih_new⟩ := ih (Nat.le_of_succ_le hm)
      have hm_lt : m < l := Nat.lt_of_succ_le hm
      have hnew_m : exploreNew (edgeIndicatorGraph x') T₀ u m =
          exploreNew (edgeIndicatorGraph x) T₀ u m := by
        ext w
        rw [mem_exploreNew, mem_exploreNew, ih_ball]
        by_cases hw_ball : w ∈ exploreBall (edgeIndicatorGraph x) T₀ u m
        · simp [hw_ball]
        · simp only [hw_ball, not_false_eq_true, and_true]
          by_cases huw : u m = w
          · subst huw; simp
          · have he_not : (⟨s(u m, w), huw⟩ : (⊤ : SimpleGraph V).edgeSet) ∉
                activeEdges v₀ i l A N := by
              intro he
              obtain ⟨w', hw'_not, he_eq⟩ := mem_activeEdges.mp he
              rcases Sym2.eq_iff.mp he_eq with ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩
              · have := enumFinset_injOn (hm_lt.trans hl) hl hu_eq; omega
              · exact hw'_not (hu_eq ▸ mem_prevExplored.mpr
                  (Or.inl ⟨Fin.last i, enumFinset_mem (hm_lt.trans hl)⟩))
            have heq := hagree ⟨s(u m, w), huw⟩ he_not
            simp only [edgeIndicatorGraph_adj]
            exact ⟨fun ⟨h, hv⟩ ↦ ⟨h, heq.trans hv⟩, fun ⟨h, hv⟩ ↦ ⟨h, heq.symm.trans hv⟩⟩
      have hball_succ : exploreBall (edgeIndicatorGraph x') T₀ u (m + 1) =
          exploreBall (edgeIndicatorGraph x) T₀ u (m + 1) := by
        classical rw [exploreBall_succ, exploreBall_succ, ih_ball, hnew_m]
      refine ⟨hball_succ, fun m' hm' ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
      · exact ih_new m' hlt
      · exact hnew_m
  have hfin := (hstep l le_rfl).2
  ext1
  · ext r w
    simp only [bfsHist]
    rw [hx'A r]
  · ext m w
    have hfst' : sphereFinset (edgeIndicatorGraph x') v₀ i = A (Fin.last i) := hx'A (Fin.last i)
    simp only [bfsHist, show (Fin.last i).1 = i from rfl, hfst', hball0]
    rw [hfin m.1 m.isLt, hxN m]

private lemma exploreBall_eq_prevExplored (v₀ : V) (i l : ℕ)
    {A : Fin (i + 1) → Finset V} {N : Fin l → Finset V}
    {x : (⊤ : SimpleGraph V).edgeSet → ℕ} (hx : bfsHist v₀ i l x = (A, N)) :
    exploreBall (edgeIndicatorGraph x) ((edgeIndicatorGraph x).closedBallFinset v₀ i)
      (enumFinset v₀ (A (Fin.last i))) l = prevExplored i l A N := by
  classical
  have hxA := bfsHist_fst hx
  have hxN := bfsHist_snd hx
  rw [exploreBall_eq_biUnion_exploreNew]
  nth_rw 1 [closedBallFinset_eq_biUnion_sphereFinset]
  ext w
  rw [Finset.mem_union, mem_prevExplored, Finset.mem_biUnion, Finset.mem_biUnion]
  simp only [Finset.mem_range]
  constructor
  · rintro (⟨r, hr, hwr⟩ | ⟨m, hm, hwm⟩)
    · exact Or.inl ⟨⟨r, hr⟩, hxA ⟨r, hr⟩ ▸ hwr⟩
    · exact Or.inr ⟨⟨m, hm⟩, hxN ⟨m, hm⟩ ▸ hwm⟩
  · rintro (⟨r, hwr⟩ | ⟨m, hwm⟩)
    · exact Or.inl ⟨r.1, r.isLt, (hxA r).symm ▸ hwr⟩
    · exact Or.inr ⟨m.1, m.isLt, (hxN m).symm ▸ hwm⟩

private lemma card_activeEdges_and_exploreNew_sum (v₀ : V) (i l : ℕ)
    {A : Fin (i + 1) → Finset V} {N : Fin l → Finset V}
    (hl : l < (A (Fin.last i)).card) {x : (⊤ : SimpleGraph V).edgeSet → ℕ}
    (hx : bfsHist v₀ i l x = (A, N)) (hx01 : ∀ e, x e = 0 ∨ x e = 1) :
    (activeEdges v₀ i l A N).card = Fintype.card V - (prevExplored i l A N).card ∧
    ((exploreNew (edgeIndicatorGraph x) ((edgeIndicatorGraph x).closedBallFinset v₀ i)
      (enumFinset v₀ (A (Fin.last i))) l).card : ℝ) =
      ∑ e ∈ activeEdges v₀ i l A N, (x e : ℝ) := by
  classical
  let u_l := enumFinset v₀ (A (Fin.last i)) l
  have hu_prev : u_l ∈ prevExplored i l A N :=
    mem_prevExplored.mpr (Or.inl ⟨Fin.last i, enumFinset_mem hl⟩)
  have hne_of_notMem : ∀ {w : V}, w ∉ prevExplored i l A N → u_l ≠ w :=
    fun hw heq ↦ hw (heq ▸ hu_prev)
  have hcard : (activeEdges v₀ i l A N).card = (Finset.univ \ prevExplored i l A N).card := by
    refine Finset.card_bij (fun e he ↦ Classical.choose (mem_activeEdges.mp he)) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, (Classical.choose_spec (mem_activeEdges.mp he)).1⟩
    · intro e₁ he₁ e₂ he₂ hw
      have h1 := (Classical.choose_spec (mem_activeEdges.mp he₁)).2
      have h2 := (Classical.choose_spec (mem_activeEdges.mp he₂)).2
      exact Subtype.ext (h1.trans (by rw [hw]; exact h2.symm))
    · intro w hw
      have hw_not : w ∉ prevExplored i l A N := (Finset.mem_sdiff.mp hw).2
      let e : (⊤ : SimpleGraph V).edgeSet := ⟨s(u_l, w), hne_of_notMem hw_not⟩
      have he : e ∈ activeEdges v₀ i l A N := mem_activeEdges.mpr ⟨w, hw_not, rfl⟩
      refine ⟨e, he, ?_⟩
      have hspec : e.1 = s(u_l, Classical.choose (mem_activeEdges.mp he)) :=
        (Classical.choose_spec (mem_activeEdges.mp he)).2
      exact (Sym2.congr_right.mp hspec).symm
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hcard
  refine ⟨hcard, ?_⟩
  have hball_eq := exploreBall_eq_prevExplored v₀ i l hx
  have hfilter_eq :
      (exploreNew (edgeIndicatorGraph x) ((edgeIndicatorGraph x).closedBallFinset v₀ i)
        (enumFinset v₀ (A (Fin.last i))) l).card =
      ((activeEdges v₀ i l A N).filter fun e ↦ x e = 1).card := by
    refine Finset.card_bij
      (fun w hw ↦ ⟨s(u_l, w), hne_of_notMem (by
        rw [mem_exploreNew, hball_eq] at hw; exact hw.2)⟩) ?_ ?_ ?_
    · intro w hw
      rw [mem_exploreNew, hball_eq, edgeIndicatorGraph_adj] at hw
      exact Finset.mem_filter.mpr ⟨mem_activeEdges.mpr ⟨w, hw.2, rfl⟩, hw.1.2⟩
    · intro _ _ _ _ heq
      exact Sym2.congr_right.mp (congrArg Subtype.val heq)
    · intro e he
      rw [Finset.mem_filter, mem_activeEdges] at he
      rcases he with ⟨⟨w, hw_not, he_eq⟩, hx1⟩
      refine ⟨w, ?_, Subtype.ext he_eq.symm⟩
      rw [mem_exploreNew, hball_eq, edgeIndicatorGraph_adj]
      refine ⟨⟨hne_of_notMem hw_not, ?_⟩, hw_not⟩
      convert hx1 using 2
      exact Subtype.ext he_eq.symm
  rw [hfilter_eq, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases hx01 e with h0 | h1
  · simp [h0]
  · simp [h1]

end GraphLocality

/-! ### 3. Probabilistic Exploration & Theorem 2 Upper Bound (`gnp_str`) -/

section RandomGraphUpperBound

universe u v

private lemma measurableSet_pi_nat {ι : Type*} [Finite ι] (s : Set (ι → ℕ)) :
    MeasurableSet s := by
  have : s = ⋃ f ∈ s, Set.univ.pi fun i ↦ ({f i} : Set ℕ) := by
    ext f
    simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, true_implies,
      exists_prop]
    exact ⟨fun hf ↦ ⟨f, hf, fun _ ↦ rfl⟩, fun ⟨g, hg, hfg⟩ ↦ (funext hfg) ▸ hg⟩
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable s) fun f _ ↦
    MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (f i)

private lemma nullMeasurableSet_comp_pi_nat {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] {X : ι → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P) (p : (ι → ℕ) → Prop) :
    NullMeasurableSet {ω | p (fun i ↦ X i ω)} P := by
  let f : Ω → ι → ℕ := fun ω i ↦ X i ω
  have hf : AEMeasurable f P := aemeasurable_pi_iff.mpr hX
  have hm : MeasurableSet ((hf.mk f) ⁻¹' {g : ι → ℕ | p g}) :=
    (measurableSet_pi_nat {g : ι → ℕ | p g}).preimage hf.measurable_mk
  refine hm.nullMeasurableSet.congr ?_
  filter_upwards [hf.ae_eq_mk] with ω hω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← hω]

private lemma integral_bernoulli_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : AEMeasurable X P)
    (h01 : ∀ ω, X ω = 0 ∨ X ω = 1) :
    ∫ ω, (X ω : ℝ) ∂P = P.real {ω | X ω = 1} := by
  let s' : Set Ω := {ω | hX.mk X ω = 1}
  have hs' : MeasurableSet s' := hX.measurable_mk (measurableSet_singleton 1)
  have hae_eq : (fun ω ↦ (X ω : ℝ)) =ᵐ[P] s'.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hX.ae_eq_mk] with ω hω
    have hω' : hX.mk X ω = X ω := hω.symm
    rcases h01 ω with h0 | h1
    · have hne : hX.mk X ω ≠ 1 := by rw [hω', h0]; decide
      simp [s', h0, hne]
    · have heq : hX.mk X ω = 1 := by rw [hω', h1]
      simp [s', h1, heq]
  have hs_ae : ({ω | X ω = 1} : Set Ω) =ᵐ[P] s' := by
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp only [Set.mem_ofPred_eq, s']
    rw [hω]
  calc ∫ ω, (X ω : ℝ) ∂P
      = ∫ ω, s'.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := integral_congr_ae hae_eq
    _ = ∫ ω in s', (1 : ℝ) ∂P := integral_indicator hs'
    _ = P.real s' := setIntegral_one_eq_measureReal
    _ = P.real {ω | X ω = 1} := measureReal_congr hs_ae.symm

private lemma exists_nat_ge_mul_rpow_exp_le_one (C s A α : ℝ) (hA : 0 < A) (hα : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (n : ℝ) ^ s * Real.exp (-A * (n : ℝ) ^ α) ≤ 1 := by
  have htend1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (s / α) * Real.exp (-A * x)) Filter.atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / α) A hA
  have htend2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ α) ^ (s / α) * Real.exp (-A * (n : ℝ) ^ α))
        Filter.atTop (𝓝 0) := by
    have hmul := (htend1.comp htend2).const_mul C
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    ring
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually_le_const zero_lt_one)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N₀ 1) hn
  have hrpow : ((n : ℝ) ^ α) ^ (s / α) = (n : ℝ) ^ s := by
    rw [← Real.rpow_mul (zero_le_one.trans hn1), mul_div_cancel₀ s hα.ne']
  rw [← hrpow]
  exact hN₀ n (le_trans (le_max_left N₀ 1) hn)

/-- Sub-exponential decay beats every inverse polynomial rate: for `A > 0`, `θ : ℝ`, and
`α > 0`, there exist `C > 0` and `N : ℕ` such that `exp (-A * n ^ α) ≤ C / n ^ θ` for all
`n ≥ N`. -/
theorem exists_sub_exp_le_div_rpow {A : ℝ} (hA : 0 < A) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.exp (-A * (n : ℝ) ^ α) ≤ C / (n : ℝ) ^ θ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge_mul_rpow_exp_le_one 1 θ A α hA hα
  refine ⟨1, one_pos, max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hn))
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos θ), mul_comm]
  simpa using hN₀ n (le_trans (le_max_left N₀ 1) hn)

private def goodStepJ {V : Type*} [Fintype V] (v₀ : V) (n : ℕ) (p_low p_up : ℝ)
    (G : SimpleGraph V) (r : ℕ) : Prop :=
  ((n : ℝ) * p_low / 4) * ((sphereFinset G v₀ r).card : ℝ) ≤
    ((sphereFinset G v₀ (r + 1)).card : ℝ) ∧
  ((sphereFinset G v₀ (r + 1)).card : ℝ) ≤
    (2 * (n : ℝ) * p_up) * ((sphereFinset G v₀ r).card : ℝ)

private def goodExploreSub {V : Type*} [Fintype V] (n : ℕ) (p_low p_up : ℝ)
    (G : SimpleGraph V) (T₀ : Finset V) (u : ℕ → V) (m : ℕ) : Prop :=
  ((n - (exploreBall G T₀ u m).card : ℕ) : ℝ) * p_low / 2 ≤ ((exploreNew G T₀ u m).card : ℝ) ∧
  ((exploreNew G T₀ u m).card : ℝ) ≤ 2 * p_up * ((n - (exploreBall G T₀ u m).card : ℕ) : ℝ)

private noncomputable def goodAt {V : Type*} [Fintype V] {Ω : Type*} (v₀ : V) (n : ℕ)
    (p_low p_up : ℝ) (i l : ℕ) (X : (⊤ : SimpleGraph V).edgeSet → Ω → ℕ) : Set Ω :=
  {ω | (∀ r < i, goodStepJ v₀ n p_low p_up (edgeIndicatorGraph (fun e ↦ X e ω)) r) ∧
    ∀ m < min l (sphereFinset (edgeIndicatorGraph (fun e ↦ X e ω)) v₀ i).card,
      let G := edgeIndicatorGraph (fun e ↦ X e ω)
      goodExploreSub n p_low p_up G (G.closedBallFinset v₀ i)
        (enumFinset v₀ (sphereFinset G v₀ i)) m}

private noncomputable def isGoodHist {V : Type*} (n : ℕ) (p_low p_up : ℝ)
    (i l : ℕ) (t : (Fin (i + 1) → Finset V) × (Fin l → Finset V)) : Prop := by
  classical
  exact (∀ r : Fin i,
    ((n : ℝ) * p_low / 4) * ((t.1 r.castSucc).card : ℝ) ≤ ((t.1 r.succ).card : ℝ) ∧
    ((t.1 r.succ).card : ℝ) ≤ (2 * (n : ℝ) * p_up) * ((t.1 r.castSucc).card : ℝ)) ∧
    (∀ m : Fin l, m.1 < (t.1 (Fin.last i)).card →
      let T_m := (Finset.univ.biUnion t.1).card +
        ∑ k : Fin l, if k.1 < m.1 then (t.2 k).card else 0
      ((n - T_m : ℕ) : ℝ) * p_low / 2 ≤ ((t.2 m).card : ℝ) ∧
      ((t.2 m).card : ℝ) ≤ 2 * p_up * ((n - T_m : ℕ) : ℝ))

private lemma goodAt_iff_isGoodHist {V : Type*} [Fintype V] {Ω : Type*} (v₀ : V) (n : ℕ)
    (p_low p_up : ℝ) (i l : ℕ) (X : (⊤ : SimpleGraph V).edgeSet → Ω → ℕ) {ω : Ω}
    {t : (Fin (i + 1) → Finset V) × (Fin l → Finset V)}
    (ht : bfsHist v₀ i l (fun e ↦ X e ω) = t) :
    ω ∈ goodAt v₀ n p_low p_up i l X ↔ isGoodHist n p_low p_up i l t := by
  classical
  let G := edgeIndicatorGraph (fun e ↦ X e ω)
  have hA := bfsHist_fst ht
  have hN := bfsHist_snd ht
  have hT0 : G.closedBallFinset v₀ i = Finset.univ.biUnion t.1 := by
    rw [closedBallFinset_eq_biUnion_sphereFinset]
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr, hw⟩ ↦ ⟨⟨r, hr⟩, (hA ⟨r, hr⟩) ▸ hw⟩,
      fun ⟨r, hw⟩ ↦ ⟨r.1, r.isLt, (hA r).symm ▸ hw⟩⟩
  have hball_card : ∀ m : Fin l,
      (exploreBall G (G.closedBallFinset v₀ i) (enumFinset v₀ (t.1 (Fin.last i))) m.1).card =
        (Finset.univ.biUnion t.1).card +
          ∑ k : Fin l, if k.1 < m.1 then (t.2 k).card else 0 := by
    intro m
    rw [card_exploreBall_eq]
    nth_rw 1 [hT0]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_range.mp hk).trans m.isLt⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ heq ↦ congrArg Fin.val heq)
      (fun k hk ↦ ⟨k.1, Finset.mem_range.mpr (Finset.mem_filter.mp hk).2, rfl⟩)
      fun k hk ↦ congrArg Finset.card (hN ⟨k, (Finset.mem_range.mp hk).trans m.isLt⟩)
  have hfst : sphereFinset G v₀ i = t.1 (Fin.last i) := hA (Fin.last i)
  simp only [goodAt, isGoodHist, Set.mem_ofPred_eq, goodStepJ, goodExploreSub]
  have h1 : (∀ r < i,
      ((n : ℝ) * p_low / 4) * ((sphereFinset G v₀ r).card : ℝ) ≤
        ((sphereFinset G v₀ (r + 1)).card : ℝ) ∧
      ((sphereFinset G v₀ (r + 1)).card : ℝ) ≤
        (2 * (n : ℝ) * p_up) * ((sphereFinset G v₀ r).card : ℝ)) ↔
      ∀ r : Fin i,
        ((n : ℝ) * p_low / 4) * ((t.1 r.castSucc).card : ℝ) ≤ ((t.1 r.succ).card : ℝ) ∧
        ((t.1 r.succ).card : ℝ) ≤ (2 * (n : ℝ) * p_up) * ((t.1 r.castSucc).card : ℝ) := by
    refine ⟨fun h r ↦ ?_, fun h r hr ↦ ?_⟩
    · have h0 := h r.1 r.isLt
      have hA1 : sphereFinset G v₀ r.1 = t.1 r.castSucc := hA r.castSucc
      have hA2 : sphereFinset G v₀ (r.1 + 1) = t.1 r.succ := hA r.succ
      rwa [hA1, hA2] at h0
    · have h0 := h ⟨r, hr⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at h0
      have hA1 : sphereFinset G v₀ r = t.1 ⟨r, hr.trans (Nat.lt_succ_self i)⟩ :=
        hA ⟨r, hr.trans (Nat.lt_succ_self i)⟩
      have hA2 : sphereFinset G v₀ (r + 1) = t.1 ⟨r + 1, Nat.succ_lt_succ hr⟩ :=
        hA ⟨r + 1, Nat.succ_lt_succ hr⟩
      rwa [← hA1, ← hA2] at h0
  have h2 : (∀ m < min l (sphereFinset G v₀ i).card,
      ((n - (exploreBall G (G.closedBallFinset v₀ i) (enumFinset v₀ (sphereFinset G v₀ i)) m).card :
        ℕ) : ℝ) * p_low / 2 ≤
        ((exploreNew G (G.closedBallFinset v₀ i) (enumFinset v₀ (sphereFinset G v₀ i)) m).card :
          ℝ) ∧
      ((exploreNew G (G.closedBallFinset v₀ i) (enumFinset v₀ (sphereFinset G v₀ i)) m).card :
        ℝ) ≤
        2 * p_up *
          ((n - (exploreBall G (G.closedBallFinset v₀ i)
            (enumFinset v₀ (sphereFinset G v₀ i)) m).card : ℕ) : ℝ)) ↔
      ∀ m : Fin l, m.1 < (t.1 (Fin.last i)).card →
        ((n - ((Finset.univ.biUnion t.1).card +
          ∑ k : Fin l, if k.1 < m.1 then (t.2 k).card else 0) : ℕ) : ℝ) * p_low / 2 ≤
          ((t.2 m).card : ℝ) ∧
        ((t.2 m).card : ℝ) ≤ 2 * p_up *
          ((n - ((Finset.univ.biUnion t.1).card +
            ∑ k : Fin l, if k.1 < m.1 then (t.2 k).card else 0) : ℕ) : ℝ) := by
    rw [hfst]
    simp only [lt_min_iff]
    refine ⟨fun h m hm ↦ ?_, fun h m ⟨hm1, hm2⟩ ↦ ?_⟩
    · have h0 := h m.1 ⟨m.isLt, hm⟩
      rwa [hball_card m, hN m] at h0
    · have h0 := h ⟨m, hm1⟩ hm2
      rwa [← hball_card ⟨m, hm1⟩, ← hN ⟨m, hm1⟩] at h0
  exact and_congr h1 h2

private lemma card_closedBallFinset_le_of_goodStep {V : Type*} [Fintype V]
    {v₀ : V} {n i : ℕ} {p_low p_up : ℝ} {G : SimpleGraph V}
    (hgood : ∀ r < i, goodStepJ v₀ n p_low p_up G r)
    (hp_up : 1 ≤ 2 * (n : ℝ) * p_up) :
    ((G.closedBallFinset v₀ i).card : ℝ) ≤ (i + 1 : ℝ) * (2 * (n : ℝ) * p_up) ^ i := by
  have hsph : ∀ r ≤ i, ((sphereFinset G v₀ r).card : ℝ) ≤ (2 * (n : ℝ) * p_up) ^ r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hstep := (hgood r (Nat.lt_of_succ_le hr)).2
      calc ((sphereFinset G v₀ (r + 1)).card : ℝ)
          ≤ (2 * (n : ℝ) * p_up) * ((sphereFinset G v₀ r).card : ℝ) := hstep
        _ ≤ (2 * (n : ℝ) * p_up) * (2 * (n : ℝ) * p_up) ^ r :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hr)) (zero_le_one.trans hp_up)
        _ = (2 * (n : ℝ) * p_up) ^ (r + 1) := (pow_succ' _ _).symm
  rw [card_closedBallFinset_eq_sum_sphereFinset, Nat.cast_sum]
  calc ∑ r ∈ Finset.range (i + 1), ((sphereFinset G v₀ r).card : ℝ)
      ≤ ∑ r ∈ Finset.range (i + 1), (2 * (n : ℝ) * p_up) ^ r :=
        Finset.sum_le_sum fun r hr ↦ hsph r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ ≤ ∑ _r ∈ Finset.range (i + 1), (2 * (n : ℝ) * p_up) ^ i :=
        Finset.sum_le_sum fun r hr ↦
          pow_le_pow_right₀ hp_up (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ = (i + 1 : ℝ) * (2 * (n : ℝ) * p_up) ^ i := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma card_exploreBall_le_div_eight {V : Type*} [Fintype V]
    {v₀ : V} {n k₁ i l : ℕ} {p_low p_up : ℝ} {G : SimpleGraph V}
    (hi : i < k₁) (hl : l ≤ (sphereFinset G v₀ i).card)
    (hgoodJ : ∀ r < i, goodStepJ v₀ n p_low p_up G r)
    (hgoodSub : ∀ m < l,
      goodExploreSub n p_low p_up G (G.closedBallFinset v₀ i)
        (enumFinset v₀ (sphereFinset G v₀ i)) m)
    (hp_up1 : 1 ≤ 2 * (n : ℝ) * p_up)
    (hbound : (k₁ : ℝ) * 2 * (2 * (n : ℝ) * p_up) ^ k₁ ≤ (n : ℝ) / 8) :
    ((exploreBall G (G.closedBallFinset v₀ i) (enumFinset v₀ (sphereFinset G v₀ i)) l).card : ℝ) ≤
      (n : ℝ) / 8 := by
  have hp_up_nn : 0 ≤ p_up := by
    by_contra hlt
    push Not at hlt
    have : 2 * (n : ℝ) * p_up ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have h2np_nn : 0 ≤ 2 * (n : ℝ) * p_up := by positivity
  have hT0_le := card_closedBallFinset_le_of_goodStep hgoodJ hp_up1
  have hL_le_T0 : ((sphereFinset G v₀ i).card : ℝ) ≤ (G.closedBallFinset v₀ i).card := by
    exact_mod_cast card_sphereFinset_le_card_closedBallFinset G v₀ i
  have hsum_new : ∑ m ∈ Finset.range l,
      ((exploreNew G (G.closedBallFinset v₀ i)
        (enumFinset v₀ (sphereFinset G v₀ i)) m).card : ℝ) ≤
      (l : ℝ) * (2 * (n : ℝ) * p_up) := by
    calc ∑ m ∈ Finset.range l,
            ((exploreNew G (G.closedBallFinset v₀ i)
              (enumFinset v₀ (sphereFinset G v₀ i)) m).card : ℝ)
        ≤ ∑ _m ∈ Finset.range l, 2 * (n : ℝ) * p_up := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hsub := (hgoodSub m (Finset.mem_range.mp hm)).2
          have hle_n : ((n - (exploreBall G (G.closedBallFinset v₀ i)
              (enumFinset v₀ (sphereFinset G v₀ i)) m).card : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.sub_le n _
          exact hsub.trans (by
            calc 2 * p_up * ((n - _ : ℕ) : ℝ) ≤ 2 * p_up * (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hle_n (by positivity)
              _ = 2 * (n : ℝ) * p_up := by ring)
      _ = (l : ℝ) * (2 * (n : ℝ) * p_up) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [card_exploreBall_eq, Nat.cast_add, Nat.cast_sum]
  have hl_le : (l : ℝ) ≤ (sphereFinset G v₀ i).card := by exact_mod_cast hl
  have hi_le : (i + 1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hi
  have hk1_le : (2 * (n : ℝ) * p_up) ^ (i + 1) ≤ (2 * (n : ℝ) * p_up) ^ k₁ :=
    pow_le_pow_right₀ hp_up1 hi
  have hnn : 0 ≤ (i + 1 : ℝ) := by positivity
  calc ((G.closedBallFinset v₀ i).card : ℝ) +
        ∑ m ∈ Finset.range l,
          ((exploreNew G (G.closedBallFinset v₀ i)
            (enumFinset v₀ (sphereFinset G v₀ i)) m).card : ℝ)
      ≤ ((G.closedBallFinset v₀ i).card : ℝ) + (l : ℝ) * (2 * (n : ℝ) * p_up) :=
        add_le_add le_rfl hsum_new
    _ ≤ ((G.closedBallFinset v₀ i).card : ℝ) +
        ((G.closedBallFinset v₀ i).card : ℝ) * (2 * (n : ℝ) * p_up) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hl_le.trans hL_le_T0) h2np_nn)
    _ = (1 + 2 * (n : ℝ) * p_up) * ((G.closedBallFinset v₀ i).card : ℝ) := by ring
    _ ≤ (2 * (2 * (n : ℝ) * p_up)) * ((i + 1 : ℝ) * (2 * (n : ℝ) * p_up) ^ i) := by
        gcongr; linarith
    _ = (i + 1 : ℝ) * 2 * (2 * (n : ℝ) * p_up) ^ (i + 1) := by rw [pow_succ']; ring
    _ ≤ (k₁ : ℝ) * 2 * (2 * (n : ℝ) * p_up) ^ (i + 1) := by gcongr
    _ ≤ (k₁ : ℝ) * 2 * (2 * (n : ℝ) * p_up) ^ k₁ := by gcongr
    _ ≤ (n : ℝ) / 8 := hbound

private lemma card_sphereFinset_ge_of_goodStep {V : Type*} [Fintype V]
    {v₀ : V} {n k₁ : ℕ} {p_low p_up : ℝ} {G : SimpleGraph V}
    (hgood : ∀ r < k₁, goodStepJ v₀ n p_low p_up G r)
    (hp_low : 0 ≤ (n : ℝ) * p_low / 4) :
    ((n : ℝ) * p_low / 4) ^ k₁ ≤ ((sphereFinset G v₀ k₁).card : ℝ) := by
  have hsph : ∀ r ≤ k₁, ((n : ℝ) * p_low / 4) ^ r ≤ ((sphereFinset G v₀ r).card : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      calc ((n : ℝ) * p_low / 4) ^ (r + 1)
          = ((n : ℝ) * p_low / 4) * ((n : ℝ) * p_low / 4) ^ r := pow_succ' _ _
        _ ≤ ((n : ℝ) * p_low / 4) * ((sphereFinset G v₀ r).card : ℝ) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hr)) hp_low
        _ ≤ ((sphereFinset G v₀ (r + 1)).card : ℝ) := (hgood r (Nat.lt_of_succ_le hr)).1
  exact hsph k₁ le_rfl

private lemma prob_fiber_inter_goodAt_ge {V : Type*} [Fintype V] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (v₀ : V) (n k₁ i l : ℕ) (hn_card : Fintype.card V = n) (hi : i < k₁)
    {p_low p_up : ℝ} (hp_low : 0 ≤ p_low) (hp_up1 : 1 ≤ 2 * (n : ℝ) * p_up)
    (hbound : (k₁ : ℝ) * 2 * (2 * (n : ℝ) * p_up) ^ k₁ ≤ (n : ℝ) / 8)
    {t : (Fin (i + 1) → Finset V) × (Fin l → Finset V)}
    (ht_good : isGoodHist n p_low p_up i l t) (hl : l < (t.1 (Fin.last i)).card)
    {X : (⊤ : SimpleGraph V).edgeSet → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ e, AEMeasurable (X e) P)
    (h01 : ∀ e ω, X e ω = 0 ∨ X e ω = 1)
    (hexp : ∀ e, p_low ≤ P.real {ω | X e ω = 1} ∧ P.real {ω | X e ω = 1} ≤ p_up) :
    (1 - 2 * Real.exp (-(n : ℝ) * p_low / 24)) *
        P.real {ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} ≤
      P.real ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} ∩ goodAt v₀ n p_low p_up i (l + 1) X) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : Fintype (⊤ : SimpleGraph V).edgeSet := Fintype.ofFinite (⊤ : SimpleGraph V).edgeSet
  have hp_up_nn : 0 ≤ p_up := by
    by_contra hlt
    push Not at hlt
    have : 2 * (n : ℝ) * p_up ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  let r : ℝ := 2 * Real.exp (-(n : ℝ) * p_low / 24)
  by_cases hne : ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} : Set Ω).Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne
    let x₀ : (⊤ : SimpleGraph V).edgeSet → ℕ := fun e ↦ X e ω₀
    have hgood₀ := (goodAt_iff_isGoodHist v₀ n p_low p_up i l X hω₀).mpr ht_good
    let G₀ := edgeIndicatorGraph x₀
    have hfst₀ : sphereFinset G₀ v₀ i = t.1 (Fin.last i) := bfsHist_fst hω₀ (Fin.last i)
    have hTprev_le : ((prevExplored i l t.1 t.2).card : ℝ) ≤ (n : ℝ) / 8 := by
      rw [← exploreBall_eq_prevExplored v₀ i l hω₀, ← hfst₀]
      exact card_exploreBall_le_div_eight hi (hfst₀ ▸ hl.le) hgood₀.1
        (fun m hm ↦ hgood₀.2 m (lt_min hm (hfst₀ ▸ hm.trans hl))) hp_up1 hbound
    let Q : Finset (⊤ : SimpleGraph V).edgeSet := activeEdges v₀ i l t.1 t.2
    let S : Finset (⊤ : SimpleGraph V).edgeSet := Finset.univ \ Q
    have hcard_Q : Q.card = n - (prevExplored i l t.1 t.2).card := by
      have h1 := (card_activeEdges_and_exploreNew_sum v₀ i l hl hω₀ fun e ↦ h01 e ω₀).1
      rwa [hn_card] at h1
    have hprev_le_nat : (prevExplored i l t.1 t.2).card ≤ n := by
      rw [← hn_card]; exact Finset.card_le_univ _
    have hQ_ge : (n : ℝ) / 2 ≤ (Q.card : ℝ) := by
      have : (Q.card : ℝ) = (n : ℝ) - ((prevExplored i l t.1 t.2).card : ℝ) := by
        rw [hcard_Q, Nat.cast_sub hprev_le_nat]
      linarith
    let lo : ℝ := (Q.card : ℝ) * p_low / 2
    let hi_b : ℝ := 2 * p_up * (Q.card : ℝ)
    let E_l : Set Ω := {ω | lo ≤ ∑ e ∈ Q, (X e ω : ℝ) ∧ ∑ e ∈ Q, (X e ω : ℝ) ≤ hi_b}
    have hinter_eq :
        ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} ∩ goodAt v₀ n p_low p_up i (l + 1) X) =
        ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} ∩ E_l) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_l]
      refine ⟨fun ⟨hfib, hω⟩ ↦ ⟨hfib, ?_⟩, fun ⟨hfib, hEl⟩ ↦ ⟨hfib, ?_⟩⟩
      · have hfst : sphereFinset (edgeIndicatorGraph (fun e ↦ X e ω)) v₀ i = t.1 (Fin.last i) :=
          bfsHist_fst hfib (Fin.last i)
        have hl_min : l < min (l + 1)
            (sphereFinset (edgeIndicatorGraph (fun e ↦ X e ω)) v₀ i).card := by
          rw [hfst]; exact lt_min (Nat.lt_succ_self l) hl
        have hsub := hω.2 l hl_min
        dsimp only [goodExploreSub] at hsub
        rw [hfst, exploreBall_eq_prevExplored v₀ i l hfib, ← hcard_Q,
          (card_activeEdges_and_exploreNew_sum v₀ i l hl hfib fun e ↦ h01 e ω).2] at hsub
        exact hsub
      · have hω_l := (goodAt_iff_isGoodHist v₀ n p_low p_up i l X hfib).mpr ht_good
        have hfst : sphereFinset (edgeIndicatorGraph (fun e ↦ X e ω)) v₀ i = t.1 (Fin.last i) :=
          bfsHist_fst hfib (Fin.last i)
        refine ⟨hω_l.1, fun m hm ↦ ?_⟩
        rw [hfst] at hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_min_iff.mp hm).1 with hml | rfl
        · exact hω_l.2 m (by rw [hfst]; exact lt_min hml (lt_min_iff.mp hm).2)
        · dsimp only [goodExploreSub]
          rw [hfst, exploreBall_eq_prevExplored v₀ i m hfib, ← hcard_Q,
            (card_activeEdges_and_exploreNew_sum v₀ i m hl hfib fun e ↦ h01 e ω).2]
          exact hEl
    let xS : Ω → (S → ℕ) := fun ω e ↦ X e.1 ω
    let xT : Ω → (Q → ℕ) := fun ω e ↦ X e.1 ω
    have hindep_ST : xS ⟂ᵢ[P] xT := hindep.indepFun_finset₀ S Q disjoint_sdiff_self_left hX
    let xExt : (S → ℕ) → (⊤ : SimpleGraph V).edgeSet → ℕ :=
      fun f e ↦ if he : e ∈ S then f ⟨e, he⟩ else x₀ e
    let sS : Set (S → ℕ) := {f | bfsHist v₀ i l (xExt f) = t}
    let sT : Set (Q → ℕ) := {g | lo ≤ ∑ e : Q, (g e : ℝ) ∧ ∑ e : Q, (g e : ℝ) ≤ hi_b}
    have hpreS : {ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} = xS ⁻¹' sS := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, sS]
      have hagree1 : ∀ e ∉ Q, X e ω = xExt (xS ω) e := fun e he ↦ by
        have heS : e ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
        dsimp only [xExt, xS]
        split_ifs
        rfl
      exact ⟨fun hω ↦ bfsHist_eq_of_agree_compl v₀ i l hl hω hagree1,
        fun hω ↦ bfsHist_eq_of_agree_compl v₀ i l hl hω fun e he ↦ (hagree1 e he).symm⟩
    have hpreT : E_l = xT ⁻¹' sT := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E_l, sT]
      rw [← Finset.sum_coe_sort Q]
    have hprob_mul : P.real ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} ∩ E_l) =
        P.real {ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} * P.real E_l := by
      rw [hpreS, hpreT, measureReal_def, measureReal_def, measureReal_def,
        hindep_ST.measure_inter_preimage_eq_mul sS sT
          (measurableSet_pi_nat sS) (measurableSet_pi_nat sT), ENNReal.toReal_mul]
    have hXR : ∀ e ∈ Q, AEMeasurable (fun ω ↦ (X e ω : ℝ)) P := fun e _ ↦
      measurable_from_top.comp_aemeasurable (hX e)
    have h01R : ∀ e ∈ Q, ∀ᵐ ω ∂P, (X e ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun e _ ↦
      Filter.Eventually.of_forall fun ω ↦ by
        rcases h01 e ω with h0 | h1
        · simp [h0]
        · simp [h1]
    have hindepR : iIndepFun (fun e ω ↦ (X e ω : ℝ)) P :=
      hindep.comp (fun _ m ↦ (m : ℝ)) fun _ ↦ measurable_from_top
    have hmean_eq : ∀ e : (⊤ : SimpleGraph V).edgeSet,
        P[fun ω ↦ (X e ω : ℝ)] = P.real {ω | X e ω = 1} :=
      fun e ↦ integral_bernoulli_natCast (hX e) (h01 e)
    have hmean_lo : (Q.card : ℝ) * p_low ≤ ∑ e ∈ Q, P[fun ω ↦ (X e ω : ℝ)] :=
      calc (Q.card : ℝ) * p_low = ∑ _e ∈ Q, p_low := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ Q, P[fun ω ↦ (X e ω : ℝ)] :=
            Finset.sum_le_sum fun e _ ↦ (hmean_eq e).symm ▸ (hexp e).1
    have hmean_hi : ∑ e ∈ Q, P[fun ω ↦ (X e ω : ℝ)] ≤ (Q.card : ℝ) * p_up :=
      calc ∑ e ∈ Q, P[fun ω ↦ (X e ω : ℝ)]
          ≤ ∑ _e ∈ Q, p_up := Finset.sum_le_sum fun e _ ↦ (hmean_eq e).symm ▸ (hexp e).2
        _ = (Q.card : ℝ) * p_up := by rw [Finset.sum_const, nsmul_eq_mul]
    have hchern_lo := unitSum_le_one_sub_mul_le_of_le hindepR hXR h01R hmean_lo
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hchern_hi := unitSum_ge_one_add_mul_le_of_le hindepR hXR h01R hmean_lo hmean_hi
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hEl_compl : P.real E_lᶜ ≤ r := by
      have hsub_compl : E_lᶜ ⊆
          {ω | ∑ e ∈ Q, (X e ω : ℝ) ≤ (1 - 1 / 2) * ((Q.card : ℝ) * p_low)} ∪
          {ω | (1 + 1 / 2) * ((Q.card : ℝ) * p_up) ≤ ∑ e ∈ Q, (X e ω : ℝ)} := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, E_l, lo, hi_b,
          not_and, not_le] at hω ⊢
        by_cases h1 : ∑ e ∈ Q, (X e ω : ℝ) < (Q.card : ℝ) * p_low / 2
        · left; linarith
        · right
          have h2 := hω (not_lt.mp h1)
          have hQ_nn : 0 ≤ (Q.card : ℝ) * p_up := mul_nonneg (Nat.cast_nonneg _) hp_up_nn
          linarith
      have hQp := mul_le_mul_of_nonneg_right hQ_ge hp_low
      have hnp_nn : 0 ≤ (n : ℝ) * p_low := mul_nonneg (Nat.cast_nonneg n) hp_low
      have hexp_lo : Real.exp (-((Q.card : ℝ) * p_low) * (1 / 2 : ℝ) ^ 2 / 2) ≤
          Real.exp (-(n : ℝ) * p_low / 24) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_hi : Real.exp (-((Q.card : ℝ) * p_low) * (1 / 2 : ℝ) ^ 2 / 3) ≤
          Real.exp (-(n : ℝ) * p_low / 24) :=
        Real.exp_le_exp.mpr (by linarith)
      calc P.real E_lᶜ
          ≤ P.real ({ω | ∑ e ∈ Q, (X e ω : ℝ) ≤ (1 - 1 / 2) * ((Q.card : ℝ) * p_low)} ∪
              {ω | (1 + 1 / 2) * ((Q.card : ℝ) * p_up) ≤ ∑ e ∈ Q, (X e ω : ℝ)}) :=
            measureReal_mono hsub_compl
        _ ≤ P.real {ω | ∑ e ∈ Q, (X e ω : ℝ) ≤ (1 - 1 / 2) * ((Q.card : ℝ) * p_low)} +
              P.real {ω | (1 + 1 / 2) * ((Q.card : ℝ) * p_up) ≤ ∑ e ∈ Q, (X e ω : ℝ)} :=
            measureReal_union_le _ _
        _ ≤ Real.exp (-((Q.card : ℝ) * p_low) * (1 / 2 : ℝ) ^ 2 / 2) +
              Real.exp (-((Q.card : ℝ) * p_low) * (1 / 2 : ℝ) ^ 2 / 3) :=
            add_le_add hchern_lo hchern_hi
        _ ≤ Real.exp (-(n : ℝ) * p_low / 24) + Real.exp (-(n : ℝ) * p_low / 24) :=
            add_le_add hexp_lo hexp_hi
        _ = r := (two_mul _).symm
    have hEl_meas : NullMeasurableSet E_l P :=
      nullMeasurableSet_comp_pi_nat hX fun x ↦
        lo ≤ ∑ e ∈ Q, (x e : ℝ) ∧ ∑ e ∈ Q, (x e : ℝ) ≤ hi_b
    have hEl_ge : 1 - r ≤ P.real E_l := by linarith [probReal_compl_eq_one_sub₀ hEl_meas]
    rw [hinter_eq, hprob_mul, mul_comm (1 - r)]
    exact mul_le_mul_of_nonneg_left hEl_ge measureReal_nonneg
  · have hempty : ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} : Set Ω) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Set.empty_inter, measureReal_empty, mul_zero]

private lemma prob_goodAt_succ_ge {V : Type*} [Fintype V] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (v₀ : V) (n k₁ i l : ℕ) (hn_card : Fintype.card V = n) (hi : i < k₁)
    {p_low p_up : ℝ} (hp_low : 0 ≤ p_low) (hp_up1 : 1 ≤ 2 * (n : ℝ) * p_up)
    (hbound : (k₁ : ℝ) * 2 * (2 * (n : ℝ) * p_up) ^ k₁ ≤ (n : ℝ) / 8)
    {X : (⊤ : SimpleGraph V).edgeSet → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ e, AEMeasurable (X e) P)
    (h01 : ∀ e ω, X e ω = 0 ∨ X e ω = 1)
    (hexp : ∀ e, p_low ≤ P.real {ω | X e ω = 1} ∧ P.real {ω | X e ω = 1} ≤ p_up) :
    (1 - 2 * Real.exp (-(n : ℝ) * p_low / 24)) * P.real (goodAt v₀ n p_low p_up i l X) ≤
      P.real (goodAt v₀ n p_low p_up i (l + 1) X) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let r : ℝ := 2 * Real.exp (-(n : ℝ) * p_low / 24)
  have hr_nn : 0 ≤ r := by positivity
  let goodFibers : Finset ((Fin (i + 1) → Finset V) × (Fin l → Finset V)) :=
    Finset.univ.filter (isGoodHist n p_low p_up i l)
  have hfib_meas : ∀ t : (Fin (i + 1) → Finset V) × (Fin l → Finset V),
      NullMeasurableSet {ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} P :=
    fun t ↦ nullMeasurableSet_comp_pi_nat hX fun x ↦ bfsHist v₀ i l x = t
  have hgood_meas : NullMeasurableSet (goodAt v₀ n p_low p_up i (l + 1) X) P :=
    nullMeasurableSet_comp_pi_nat hX fun x ↦
      (∀ r < i, goodStepJ v₀ n p_low p_up (edgeIndicatorGraph x) r) ∧
      ∀ m < min (l + 1) (sphereFinset (edgeIndicatorGraph x) v₀ i).card,
        let G := edgeIndicatorGraph x
        goodExploreSub n p_low p_up G (G.closedBallFinset v₀ i)
          (enumFinset v₀ (sphereFinset G v₀ i)) m
  have hgood_eq : goodAt v₀ n p_low p_up i l X =
      ⋃ t ∈ goodFibers, {ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, goodFibers]
    exact ⟨fun hω ↦ ⟨_, (goodAt_iff_isGoodHist v₀ n p_low p_up i l X rfl).mp hω, rfl⟩,
      fun ⟨t, ht, hω⟩ ↦ (goodAt_iff_isGoodHist v₀ n p_low p_up i l X hω).mpr ht⟩
  have hgood_succ_sub : goodAt v₀ n p_low p_up i (l + 1) X ⊆ goodAt v₀ n p_low p_up i l X := by
    intro ω hω
    exact ⟨hω.1, fun m hm ↦ hω.2 m (lt_of_lt_of_le hm (min_le_min_right _ (Nat.le_succ l)))⟩
  have hgood_succ_eq : goodAt v₀ n p_low p_up i (l + 1) X =
      ⋃ t ∈ goodFibers,
        ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} ∩ goodAt v₀ n p_low p_up i (l + 1) X) := by
    ext ω
    constructor
    · intro hω
      have hω' := hgood_succ_sub hω
      rw [hgood_eq] at hω'
      rcases Set.mem_iUnion₂.mp hω' with ⟨t, ht, hfib⟩
      exact Set.mem_iUnion₂.mpr ⟨t, ht, ⟨hfib, hω⟩⟩
    · intro hω
      rcases Set.mem_iUnion₂.mp hω with ⟨_, _, _, h⟩
      exact h
  have hdisj1 : Set.Pairwise (↑goodFibers)
      (Function.onFun (AEDisjoint P) fun t ↦ {ω | bfsHist v₀ i l (fun e ↦ X e ω) = t}) :=
    fun _ _ _ _ hne ↦
      Disjoint.aedisjoint (Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
  have hdisj2 : Set.Pairwise (↑goodFibers)
      (Function.onFun (AEDisjoint P) fun t ↦
        ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} ∩ goodAt v₀ n p_low p_up i (l + 1) X)) :=
    fun _ _ _ _ hne ↦
      Disjoint.aedisjoint (Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1))
  have hP1 : P.real (goodAt v₀ n p_low p_up i l X) =
      ∑ t ∈ goodFibers, P.real {ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} :=
    hgood_eq ▸ measureReal_biUnion_finset₀ hdisj1 (fun t _ ↦ hfib_meas t)
  have hP2 : P.real (goodAt v₀ n p_low p_up i (l + 1) X) =
      ∑ t ∈ goodFibers,
        P.real ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} ∩ goodAt v₀ n p_low p_up i (l + 1) X) := by
    nth_rw 1 [hgood_succ_eq]
    exact measureReal_biUnion_finset₀ hdisj2 (fun t _ ↦ (hfib_meas t).inter hgood_meas)
  rw [hP1, hP2, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht_good : isGoodHist n p_low p_up i l t := (Finset.mem_filter.mp ht).2
  rcases le_or_gt (t.1 (Fin.last i)).card l with hle | hl
  · have heq : ({ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} ∩ goodAt v₀ n p_low p_up i (l + 1) X) =
        {ω | bfsHist v₀ i l (fun e ↦ X e ω) = t} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hfib
      have hω_l := (goodAt_iff_isGoodHist v₀ n p_low p_up i l X hfib).mpr ht_good
      have hsph_eq :
          (sphereFinset (edgeIndicatorGraph (fun e ↦ X e ω)) v₀ i).card =
            (t.1 (Fin.last i)).card :=
        congrArg Finset.card (bfsHist_fst hfib (Fin.last i))
      refine ⟨hω_l.1, fun m hm ↦ hω_l.2 m ?_⟩
      have hmin : min (l + 1) (t.1 (Fin.last i)).card = min l (t.1 (Fin.last i)).card := by omega
      rwa [hsph_eq, hmin, ← hsph_eq] at hm
    rw [heq]
    exact mul_le_of_le_one_left measureReal_nonneg (sub_le_self 1 hr_nn)
  · exact prob_fiber_inter_goodAt_ge v₀ n k₁ i l hn_card hi hp_low hp_up1 hbound ht_good hl
      hindep hX h01 hexp

/-- Upper bound of Theorem 2 (Eq. (3.4)): for every `k : ℕ`
(in particular `k ≥ 3`), `β < 1`, `0 ≤ δ_low ≤ δ_up`, `γ₁, γ₂ > 0`, and
`kHalf k * (1 - β + δ_up) < 1` (which forces `0 < β` and `δ_up < β` whenever `k ≥ 3`), there exist
constants `D₂ > 0`, `D_exp > 0`, and `N₀ : ℕ` such that for all `n ≥ N₀` and any `n`-vertex
inhomogeneous random graph `G` with independent `{0, 1}` edge indicators of probability
`h(e) / n ^ β` satisfying `γ₁ * n ^ δ_low ≤ h(e) ≤ γ₂ * n ^ δ_up`,
`ν_k(G) ≤ D₂ * n ^ (1 - kHalf k * (1 - β + δ_low))` with probability at least
`1 - exp (-D_exp * n ^ (1 - β + δ_low))`. -/
theorem randomGraph_strongMatchingNum_upper_bound
    {k : ℕ}
    {β δ_low δ_up γ₁ γ₂ : ℝ} (hβ1 : β < 1)
    (hδ_low : 0 ≤ δ_low) (hδ_le : δ_low ≤ δ_up)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hk₁ : (kHalf k : ℝ) * (1 - β + δ_up) < 1) :
    ∃ D₂ > (0 : ℝ), ∃ D_exp > (0 : ℝ), ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n →
        ∀ {V : Type u} [Fintype V], Fintype.card V = n →
        ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
          (h : (⊤ : SimpleGraph V).edgeSet → ℝ),
          (∀ e, γ₁ * (n : ℝ) ^ δ_low ≤ h e ∧ h e ≤ γ₂ * (n : ℝ) ^ δ_up) →
          ∀ (X : (⊤ : SimpleGraph V).edgeSet → Ω → ℕ),
            iIndepFun X P →
            (∀ e, AEMeasurable (X e) P) →
            (∀ e ω, X e ω = 0 ∨ X e ω = 1) →
            (∀ e, P.real {ω | X e ω = 1} = h e / (n : ℝ) ^ β) →
            1 - Real.exp (-D_exp * (n : ℝ) ^ (1 - β + δ_low)) ≤
              P.real {ω |
                ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum k : ℝ) ≤
                  D₂ * (n : ℝ) ^ (1 - (kHalf k : ℝ) * (1 - β + δ_low))} := by
  let k₁ : ℕ := kHalf k
  let α_low : ℝ := 1 - β + δ_low
  let α_up : ℝ := 1 - β + δ_up
  let gap : ℝ := 1 - (k₁ : ℝ) * α_up
  have hα_low : 0 < α_low := by dsimp [α_low]; linarith
  have hα_up : 0 < α_up := by dsimp [α_up]; linarith [hα_low]
  have hgap : 0 < gap := sub_pos.mpr hk₁
  let D₂ : ℝ := (4 / γ₁) ^ k₁
  let D_exp : ℝ := γ₁ / 48
  have hD₂ : 0 < D₂ := pow_pos (div_pos (by norm_num) hγ₁) k₁
  have hD_exp : 0 < D_exp := div_pos hγ₁ (by norm_num)
  have hN_up_ex : ∃ N_up : ℕ, ∀ n : ℕ, N_up ≤ n → 1 ≤ 2 * γ₂ * (n : ℝ) ^ α_up := by
    obtain ⟨N_up0, hN_up0⟩ := Filter.eventually_atTop.mp
      (((tendsto_rpow_atTop hα_up).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (1 / (2 * γ₂)))
    refine ⟨N_up0, fun n hn ↦ ?_⟩
    have h2γ : 0 < 2 * γ₂ := by positivity
    calc (1 : ℝ) = (2 * γ₂) * (1 / (2 * γ₂)) := by field_simp
      _ ≤ (2 * γ₂) * (n : ℝ) ^ α_up := mul_le_mul_of_nonneg_left (hN_up0 n hn) h2γ.le
      _ = 2 * γ₂ * (n : ℝ) ^ α_up := by ring
  obtain ⟨N_up, hN_up⟩ := hN_up_ex
  obtain ⟨N_gap, hN_gap⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (16 * (k₁ : ℝ) * (2 * γ₂) ^ k₁))
  obtain ⟨N_r, hN_r⟩ :=
    exists_nat_ge_mul_rpow_exp_le_one 2 1 (γ₁ / 24) α_low (by positivity) hα_low
  obtain ⟨N_u, hN_u⟩ :=
    exists_nat_ge_mul_rpow_exp_le_one (2 * (k₁ : ℝ)) 2 D_exp α_low hD_exp hα_low
  let N₀ : ℕ := max (max N_up N_gap) (max N_r (max N_u 2))
  refine ⟨D₂, hD₂, D_exp, hD_exp, N₀, fun n hn V _ hn_card Ω _ P h hh X hindep hX h01 hexp ↦ ?_⟩
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right N_u 2)
    (le_trans (le_max_right N_r _) (le_max_right _ _))) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  let _ : Nonempty V := Fintype.card_pos_iff.mp (hn_card.symm ▸ lt_of_lt_of_le (by decide) hn2)
  let p_low : ℝ := γ₁ / (n : ℝ) ^ (β - δ_low)
  let p_up : ℝ := γ₂ / (n : ℝ) ^ (β - δ_up)
  have hp_low_nn : 0 ≤ p_low := div_nonneg hγ₁.le (Real.rpow_pos_of_pos hn_pos _).le
  have hp_up_nn : 0 ≤ p_up := div_nonneg hγ₂.le (Real.rpow_pos_of_pos hn_pos _).le
  have hnp_low : (n : ℝ) * p_low = γ₁ * (n : ℝ) ^ α_low := by
    dsimp only [p_low, α_low]
    calc (n : ℝ) * (γ₁ / (n : ℝ) ^ (β - δ_low))
        = γ₁ * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (β - δ_low)) := by rw [Real.rpow_one]; ring
      _ = γ₁ * (n : ℝ) ^ α_low := by rw [← Real.rpow_sub hn_pos]; congr 2; ring
  have hnp_up : (n : ℝ) * p_up = γ₂ * (n : ℝ) ^ α_up := by
    dsimp only [p_up, α_up]
    calc (n : ℝ) * (γ₂ / (n : ℝ) ^ (β - δ_up))
        = γ₂ * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (β - δ_up)) := by rw [Real.rpow_one]; ring
      _ = γ₂ * (n : ℝ) ^ α_up := by rw [← Real.rpow_sub hn_pos]; congr 2; ring
  have hp_up1 : 1 ≤ 2 * (n : ℝ) * p_up := by
    rw [mul_assoc, hnp_up, ← mul_assoc]
    exact hN_up n (le_trans (le_trans (le_max_left N_up N_gap) (le_max_left _ _)) hn)
  have hbound : (k₁ : ℝ) * 2 * (2 * (n : ℝ) * p_up) ^ k₁ ≤ (n : ℝ) / 8 := by
    have hgap_le := hN_gap n (le_trans (le_trans (le_max_right N_up N_gap) (le_max_left _ _)) hn)
    dsimp only [Function.comp_apply] at hgap_le
    have hM : 2 * (n : ℝ) * p_up = (2 * γ₂) * (n : ℝ) ^ α_up := by rw [mul_assoc, hnp_up]; ring
    rw [hM, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α_up) k₁, ← Real.rpow_mul hn_pos.le]
    calc (k₁ : ℝ) * 2 * ((2 * γ₂) ^ k₁ * (n : ℝ) ^ (α_up * (k₁ : ℝ)))
        = (16 * (k₁ : ℝ) * (2 * γ₂) ^ k₁) / 8 * (n : ℝ) ^ (α_up * (k₁ : ℝ)) := by ring
      _ ≤ ((n : ℝ) ^ gap / 8) * (n : ℝ) ^ (α_up * (k₁ : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (gap + α_up * (k₁ : ℝ)) / 8 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) / 8 := by
          have hex : gap + α_up * (k₁ : ℝ) = 1 := by dsimp [gap]; ring
          rw [hex, Real.rpow_one]
  let r : ℝ := 2 * Real.exp (-(n : ℝ) * p_low / 24)
  have hnr_le1 : (n : ℝ) * r ≤ 1 := by
    have h1 := hN_r n (le_trans (le_trans (le_max_left N_r _) (le_max_right _ _)) hn)
    have hexp_eq : -(n : ℝ) * p_low / 24 = -(γ₁ / 24) * (n : ℝ) ^ α_low := by
      calc -(n : ℝ) * p_low / 24 = -((n : ℝ) * p_low) / 24 := by ring
        _ = -(γ₁ * (n : ℝ) ^ α_low) / 24 := by rw [hnp_low]
        _ = -(γ₁ / 24) * (n : ℝ) ^ α_low := by ring
    calc (n : ℝ) * r
        = 2 * (n : ℝ) ^ (1 : ℝ) * Real.exp (-(γ₁ / 24) * (n : ℝ) ^ α_low) := by
          dsimp only [r]; rw [Real.rpow_one, hexp_eq]; ring
      _ ≤ 1 := h1
  have hr_nn : 0 ≤ r := by positivity
  have hr_le1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr_nn hn1) hnr_le1
  have h1nr_nn : 0 ≤ 1 - (n : ℝ) * r := sub_nonneg.mpr hnr_le1
  have hexp_bounds : ∀ e, p_low ≤ P.real {ω | X e ω = 1} ∧ P.real {ω | X e ω = 1} ≤ p_up := by
    intro e
    rw [hexp e]
    have hnb_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) hnb_pos]
      calc γ₁ * (n : ℝ) ^ β
          = γ₁ * (n : ℝ) ^ δ_low * (n : ℝ) ^ (β - δ_low) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
        _ ≤ h e * (n : ℝ) ^ (β - δ_low) :=
            mul_le_mul_of_nonneg_right (hh e).1 (Real.rpow_pos_of_pos hn_pos _).le
    · rw [div_le_div_iff₀ hnb_pos (Real.rpow_pos_of_pos hn_pos _)]
      calc h e * (n : ℝ) ^ (β - δ_up)
          ≤ γ₂ * (n : ℝ) ^ δ_up * (n : ℝ) ^ (β - δ_up) :=
            mul_le_mul_of_nonneg_right (hh e).2 (Real.rpow_pos_of_pos hn_pos _).le
        _ = γ₂ * (n : ℝ) ^ β := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
  let goodUpTo : V → ℕ → Set Ω := fun v₀ i ↦
    {ω | ∀ r' < i, goodStepJ v₀ n p_low p_up (edgeIndicatorGraph (fun e ↦ X e ω)) r'}
  have hstep_i : ∀ v₀ : V, ∀ i < k₁,
      (1 - (n : ℝ) * r) * P.real (goodUpTo v₀ i) ≤ P.real (goodUpTo v₀ (i + 1)) := by
    intro v₀ i hi
    have h_l : ∀ l : ℕ, (1 - r) ^ l * P.real (goodAt v₀ n p_low p_up i 0 X) ≤
        P.real (goodAt v₀ n p_low p_up i l X) := by
      intro l
      induction l with
      | zero => simp
      | succ l ih =>
        calc (1 - r) ^ (l + 1) * P.real (goodAt v₀ n p_low p_up i 0 X)
            = (1 - r) * ((1 - r) ^ l * P.real (goodAt v₀ n p_low p_up i 0 X)) := by
              rw [pow_succ']; ring
          _ ≤ (1 - r) * P.real (goodAt v₀ n p_low p_up i l X) :=
              mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hr_le1)
          _ ≤ P.real (goodAt v₀ n p_low p_up i (l + 1) X) :=
              prob_goodAt_succ_ge v₀ n k₁ i l hn_card hi hp_low_nn hp_up1 hbound
                hindep hX h01 hexp_bounds
    have h0_eq : goodAt v₀ n p_low p_up i 0 X = goodUpTo v₀ i := by
      ext ω; simp [goodAt, goodUpTo]
    have hn_sub : goodAt v₀ n p_low p_up i n X ⊆ goodUpTo v₀ (i + 1) := by
      intro ω hω r' hr'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
      · exact hω.1 r' hlt
      · let G := edgeIndicatorGraph (fun e ↦ X e ω)
        let S_i := sphereFinset G v₀ r'
        let u := enumFinset v₀ S_i
        have hmin_eq : min n S_i.card = S_i.card :=
          min_eq_right (hn_card ▸ Finset.card_le_univ S_i)
        have hsum_eq : ∑ l ∈ Finset.range S_i.card,
            ((exploreNew G (G.closedBallFinset v₀ r') u l).card : ℝ) =
            ((sphereFinset G v₀ (r' + 1)).card : ℝ) := by
          rw [← Nat.cast_sum, sum_card_exploreNew_eq_card_sphereFinset G v₀ r' S_i.card u
            (fun _ hl ↦ enumFinset_mem hl) (fun _ hw ↦ exists_enumFinset_eq hw)]
        have hball_le : ∀ l < S_i.card,
            ((n - (exploreBall G (G.closedBallFinset v₀ r') u l).card : ℕ) : ℝ) ≤ (n : ℝ) :=
          fun _ _ ↦ by exact_mod_cast Nat.sub_le n _
        have hball_ge : ∀ l < S_i.card,
            (n : ℝ) / 2 ≤ ((n - (exploreBall G (G.closedBallFinset v₀ r') u l).card : ℕ) : ℝ) := by
          intro l hl
          have hball_card := card_exploreBall_le_div_eight hi hl.le hω.1
            (fun m hm ↦ hω.2 m (by rw [hmin_eq]; exact hm.trans hl)) hp_up1 hbound
          have hle_nat : (exploreBall G (G.closedBallFinset v₀ r') u l).card ≤ n := by
            rw [← hn_card]; exact Finset.card_le_univ _
          rw [Nat.cast_sub hle_nat]
          linarith
        dsimp only [goodStepJ]
        rw [← hsum_eq]
        refine ⟨?_, ?_⟩
        · calc ((n : ℝ) * p_low / 4) * (S_i.card : ℝ)
              = ∑ _l ∈ Finset.range S_i.card, ((n : ℝ) / 2) * p_low / 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ ≤ ∑ l ∈ Finset.range S_i.card,
                  ((n - (exploreBall G (G.closedBallFinset v₀ r') u l).card : ℕ) : ℝ) * p_low /
                    2 := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                nlinarith [hball_ge l (Finset.mem_range.mp hl), hp_low_nn]
            _ ≤ ∑ l ∈ Finset.range S_i.card,
                  ((exploreNew G (G.closedBallFinset v₀ r') u l).card : ℝ) := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                exact (hω.2 l (by rw [hmin_eq]; exact Finset.mem_range.mp hl)).1
        · calc ∑ l ∈ Finset.range S_i.card,
                  ((exploreNew G (G.closedBallFinset v₀ r') u l).card : ℝ)
              ≤ ∑ l ∈ Finset.range S_i.card, 2 * p_up *
                    ((n - (exploreBall G (G.closedBallFinset v₀ r') u l).card : ℕ) : ℝ) :=
                Finset.sum_le_sum fun l hl ↦
                  (hω.2 l (by rw [hmin_eq]; exact Finset.mem_range.mp hl)).2
            _ ≤ ∑ _l ∈ Finset.range S_i.card, 2 * p_up * (n : ℝ) :=
                Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
                  (hball_le l (Finset.mem_range.mp hl)) (by positivity)
            _ = (2 * (n : ℝ) * p_up) * (S_i.card : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hbern : 1 - (n : ℝ) * r ≤ (1 - r) ^ n := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -r) n
    calc (1 - (n : ℝ) * r) * P.real (goodUpTo v₀ i)
        ≤ (1 - r) ^ n * P.real (goodUpTo v₀ i) :=
          mul_le_mul_of_nonneg_right hbern measureReal_nonneg
      _ ≤ P.real (goodAt v₀ n p_low p_up i n X) := h0_eq ▸ h_l n
      _ ≤ P.real (goodUpTo v₀ (i + 1)) := measureReal_mono hn_sub (by finiteness)
  have hgood_k₁ : ∀ v₀ : V, 1 - (k₁ : ℝ) * ((n : ℝ) * r) ≤ P.real (goodUpTo v₀ k₁) := by
    intro v₀
    have hind : ∀ i ≤ k₁, (1 - (n : ℝ) * r) ^ i ≤ P.real (goodUpTo v₀ i) := by
      intro i
      induction i with
      | zero =>
        intro _
        have : goodUpTo v₀ 0 = Set.univ := by ext ω; simp [goodUpTo]
        simp [this]
      | succ i ih =>
        intro hi
        calc (1 - (n : ℝ) * r) ^ (i + 1)
            = (1 - (n : ℝ) * r) * (1 - (n : ℝ) * r) ^ i := by rw [pow_succ']
          _ ≤ (1 - (n : ℝ) * r) * P.real (goodUpTo v₀ i) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) h1nr_nn
          _ ≤ P.real (goodUpTo v₀ (i + 1)) := hstep_i v₀ i (Nat.lt_of_succ_le hi)
    have hpow : 1 - (k₁ : ℝ) * ((n : ℝ) * r) ≤ (1 - (n : ℝ) * r) ^ k₁ := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((n : ℝ) * r)) k₁
    exact hpow.trans (hind k₁ le_rfl)
  let allGood : Set Ω := ⋂ v₀ : V, goodUpTo v₀ k₁
  have hcompl_le : P.real allGoodᶜ ≤ Real.exp (-D_exp * (n : ℝ) ^ α_low) := by
    have hsum_le : P.real allGoodᶜ ≤ ∑ v₀ : V, P.real ((goodUpTo v₀ k₁)ᶜ) := by
      rw [show allGoodᶜ = ⋃ v₀ : V, (goodUpTo v₀ k₁)ᶜ from Set.compl_iInter _]
      exact measureReal_iUnion_fintype_le _
    have hterm_le : ∀ v₀ : V, P.real ((goodUpTo v₀ k₁)ᶜ) ≤ (k₁ : ℝ) * (n : ℝ) * r := fun v₀ ↦ by
      have hm_v₀ : NullMeasurableSet (goodUpTo v₀ k₁) P :=
        nullMeasurableSet_comp_pi_nat hX fun x ↦
          ∀ r' < k₁, goodStepJ v₀ n p_low p_up (edgeIndicatorGraph x) r'
      rw [probReal_compl_eq_one_sub₀ hm_v₀]
      linarith [hgood_k₁ v₀]
    have hfin_le :
        P.real allGoodᶜ ≤ 2 * (k₁ : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * p_low / 24) :=
      calc P.real allGoodᶜ
          ≤ ∑ v₀ : V, P.real ((goodUpTo v₀ k₁)ᶜ) := hsum_le
        _ ≤ ∑ _v₀ : V, (k₁ : ℝ) * (n : ℝ) * r := Finset.sum_le_sum fun v₀ _ ↦ hterm_le v₀
        _ = (n : ℝ) * ((k₁ : ℝ) * (n : ℝ) * r) := by
            rw [Finset.sum_const, Finset.card_univ, hn_card, nsmul_eq_mul]
        _ = 2 * (k₁ : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * p_low / 24) := by
            dsimp only [r]; ring
    have h1 := hN_u n (le_trans (le_trans (le_max_left N_u 2)
      (le_trans (le_max_right N_r _) (le_max_right _ _))) hn)
    rw [Real.rpow_two (n : ℝ)] at h1
    have hexp_split : Real.exp (-(n : ℝ) * p_low / 24) =
        Real.exp (-D_exp * (n : ℝ) ^ α_low) * Real.exp (-D_exp * (n : ℝ) ^ α_low) := by
      rw [← Real.exp_add]
      congr 1
      calc -(n : ℝ) * p_low / 24
          = -((n : ℝ) * p_low) / 24 := by ring
        _ = -(γ₁ * (n : ℝ) ^ α_low) / 24 := by rw [hnp_low]
        _ = -D_exp * (n : ℝ) ^ α_low + -D_exp * (n : ℝ) ^ α_low := by
            dsimp only [D_exp]; ring
    calc P.real allGoodᶜ
        ≤ 2 * (k₁ : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * p_low / 24) := hfin_le
      _ = (2 * (k₁ : ℝ) * (n : ℝ) ^ 2 * Real.exp (-D_exp * (n : ℝ) ^ α_low)) *
            Real.exp (-D_exp * (n : ℝ) ^ α_low) := by rw [hexp_split]; ring
      _ ≤ 1 * Real.exp (-D_exp * (n : ℝ) ^ α_low) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-D_exp * (n : ℝ) ^ α_low) := one_mul _
  have hall_meas : NullMeasurableSet allGood P :=
    NullMeasurableSet.iInter fun v₀ ↦
      nullMeasurableSet_comp_pi_nat hX fun x ↦
        ∀ r' < k₁, goodStepJ v₀ n p_low p_up (edgeIndicatorGraph x) r'
  have hall_ge : 1 - Real.exp (-D_exp * (n : ℝ) ^ α_low) ≤ P.real allGood := by
    linarith [probReal_compl_eq_one_sub₀ hall_meas]
  have hsub_target : allGood ⊆
      {ω | ((edgeIndicatorGraph (fun e ↦ X e ω)).strongMatchingNum k : ℝ) ≤
        D₂ * (n : ℝ) ^ (1 - (k₁ : ℝ) * α_low)} := by
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, goodUpTo, allGood] at hω
    let G := edgeIndicatorGraph (fun e ↦ X e ω)
    have hball_ge : ∀ v₀ : V,
        (γ₁ / 4) ^ k₁ * (n : ℝ) ^ ((k₁ : ℝ) * α_low) ≤
          ((G.closedBallFinset v₀ k₁).card : ℝ) := fun v₀ ↦ by
      have hsph := card_sphereFinset_ge_of_goodStep (hω v₀)
        (div_nonneg (mul_nonneg hn_pos.le hp_low_nn) (by norm_num))
      have hle_ball :
          ((sphereFinset G v₀ k₁).card : ℝ) ≤ ((G.closedBallFinset v₀ k₁).card : ℝ) := by
        exact_mod_cast card_sphereFinset_le_card_closedBallFinset G v₀ k₁
      have hpow_eq : ((n : ℝ) * p_low / 4) ^ k₁ =
          (γ₁ / 4) ^ k₁ * (n : ℝ) ^ ((k₁ : ℝ) * α_low) := by
        rw [hnp_low, show γ₁ * (n : ℝ) ^ α_low / 4 = (γ₁ / 4) * (n : ℝ) ^ α_low by ring,
          mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α_low) k₁, ← Real.rpow_mul hn_pos.le,
          mul_comm α_low (k₁ : ℝ)]
      exact hpow_eq ▸ hsph.trans hle_ball
    let m_min : ℕ :=
      (Finset.univ.image (fun u : V ↦ (G.closedBallFinset u k₁).card)).min'
        (Finset.univ_nonempty.image _)
    have hm_ge : (γ₁ / 4) ^ k₁ * (n : ℝ) ^ ((k₁ : ℝ) * α_low) ≤ (m_min : ℝ) := by
      have hm_mem := Finset.min'_mem _
        (Finset.univ_nonempty.image (fun u : V ↦ (G.closedBallFinset u k₁).card))
      rcases Finset.mem_image.mp hm_mem with ⟨u, _, hu⟩
      have hu' : m_min = (G.closedBallFinset u k₁).card := hu.symm
      rw [hu']
      exact hball_ge u
    have hdenom_pos : 0 < (γ₁ / 4) ^ k₁ * (n : ℝ) ^ ((k₁ : ℝ) * α_low) := by positivity
    calc (G.strongMatchingNum k : ℝ)
        ≤ (Fintype.card V : ℝ) / (m_min : ℝ) := strongMatching_ballPacking_upper_bound G k
      _ = (n : ℝ) / (m_min : ℝ) := by rw [hn_card]
      _ ≤ (n : ℝ) / ((γ₁ / 4) ^ k₁ * (n : ℝ) ^ ((k₁ : ℝ) * α_low)) :=
          div_le_div_of_nonneg_left hn_pos.le hdenom_pos hm_ge
      _ = D₂ * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((k₁ : ℝ) * α_low)) := by
          dsimp only [D₂]
          rw [Real.rpow_one, div_pow, div_pow]
          field_simp
      _ = D₂ * (n : ℝ) ^ (1 - (k₁ : ℝ) * α_low) := by
          rw [← Real.rpow_sub hn_pos]
  exact hall_ge.trans (measureReal_mono hsub_target (by finiteness))

end RandomGraphUpperBound

end Papers.arxiv_2108_07650
