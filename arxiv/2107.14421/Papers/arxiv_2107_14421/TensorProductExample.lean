module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import Papers.arxiv_2107_14421.Preliminaries
public import Papers.arxiv_2107_14421.LexiProductExample
public import PaperLib.Combinatorics.SimpleGraph.PerfectMatchingHamiltonian.Prism
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import PaperLib.Combinatorics.FailedZeroForcing.Products
import PaperLib.Combinatorics.SimpleGraph.Spectrum
import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tensor-Product $2 \pi^2$ Asymptotic Gap Family: Construction & Diameter

This module defines the tensor-product graph family
`tensorPrismLex r m := C_r ⊗ ((Prism_3) ∘ K̄_m)` from Section 6.1 of Yueheng Zhang's
"On the principal eigenvector of a graph" (`arXiv:2107.14421`) and establishes its basic
combinatorial and metric properties under standard Lean axioms:

1. **Graph construction & regularity**: `prismLex`, `tensorPrismLex`, `card_tensorPrismLex`, and
   `isRegularOfDegree_tensorPrismLex`.
2. **Connectivity & exact diameter**: `connected_tensorPrismLex` and `diam_tensorPrismLex`
   (`diam = r / 2` for even `8 ≤ r` and `1 ≤ m`).
-/

public section

namespace Papers.arxiv_2107_14421

open PaperLib
open scoped Matrix Kronecker Polynomial

/-! ### 1. Definitions & Basic API -/

section Definitions

/-- The lexicographic product `(prismGraph 3) ∘ K̄_m` of the `3`-prism with the `m`-vertex
edgeless graph. -/
def prismLex (m : ℕ) : SimpleGraph ((Fin 3 × Bool) × Fin m) :=
  (SimpleGraph.prismGraph 3).lexProd (⊥ : SimpleGraph (Fin m))

/-- Definitional unfolding of `prismLex`. -/
theorem prismLex_def (m : ℕ) :
    prismLex m = (SimpleGraph.prismGraph 3).lexProd (⊥ : SimpleGraph (Fin m)) := by
  rfl

/-- Characterization of adjacency in `prismLex m`. -/
@[simp, grind =]
theorem prismLex_adj {m : ℕ} {x y : (Fin 3 × Bool) × Fin m} :
    (prismLex m).Adj x y ↔ (SimpleGraph.prismGraph 3).Adj x.1 y.1 := by
  simp [prismLex_def]

/-- Decidable adjacency relation for `prismLex m`. -/
instance instDecidableRelPrismLexAdj (m : ℕ) : DecidableRel (prismLex m).Adj :=
  fun _ _ ↦ decidable_of_iff' _ prismLex_adj

/-- The tensor product `C_r ⊗ ((prismGraph 3) ∘ K̄_m)` realizing the literal `2 * π^2`
asymptotic spectral-gap family. -/
def tensorPrismLex (r m : ℕ) : SimpleGraph (Fin r × ((Fin 3 × Bool) × Fin m)) :=
  (SimpleGraph.cycleGraph r).tensorProd (prismLex m)

/-- Definitional unfolding of `tensorPrismLex`. -/
theorem tensorPrismLex_def (r m : ℕ) :
    tensorPrismLex r m = (SimpleGraph.cycleGraph r).tensorProd (prismLex m) := by
  rfl

/-- Characterization of adjacency in `tensorPrismLex r m`. -/
@[simp, grind =]
theorem tensorPrismLex_adj {r m : ℕ} {x y : Fin r × ((Fin 3 × Bool) × Fin m)} :
    (tensorPrismLex r m).Adj x y ↔
      (SimpleGraph.cycleGraph r).Adj x.1 y.1 ∧ (prismLex m).Adj x.2 y.2 := by
  simp [tensorPrismLex_def]

/-- Decidable adjacency relation for `tensorPrismLex r m`. -/
instance instDecidableRelTensorPrismLexAdj (r m : ℕ) :
    DecidableRel (tensorPrismLex r m).Adj :=
  fun _ _ ↦ decidable_of_iff' _ tensorPrismLex_adj

/-- Vertex count of `tensorPrismLex r m`: `r * (6 * m)`. -/
theorem card_tensorPrismLex (r m : ℕ) :
    Fintype.card (Fin r × ((Fin 3 × Bool) × Fin m)) = r * (6 * m) := by
  simp

private lemma isRegularOfDegree_prismLex {m : ℕ} (_hm : 1 ≤ m) :
    (prismLex m).IsRegularOfDegree (3 * m) := by
  intro ⟨x, i⟩
  have hdegP : (SimpleGraph.prismGraph 3).degree x = 3 :=
    SimpleGraph.isRegularOfDegree_prismGraph (by decide) x
  have hnb : (prismLex m).neighborFinset (x, i) =
      (SimpleGraph.prismGraph 3).neighborFinset x ×ˢ (Finset.univ : Finset (Fin m)) := by
    ext ⟨y, j⟩; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree, hdegP]

/-- For `3 ≤ r` and `1 ≤ m`, `tensorPrismLex r m` is `(6 * m)`-regular. -/
theorem isRegularOfDegree_tensorPrismLex {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) :
    (tensorPrismLex r m).IsRegularOfDegree (6 * m) := by
  intro ⟨u, v⟩
  have hdegC : (SimpleGraph.cycleGraph r).degree u = 2 := by
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 3 := ⟨r - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  have hnb : (tensorPrismLex r m).neighborFinset (u, v) =
      (SimpleGraph.cycleGraph r).neighborFinset u ×ˢ (prismLex m).neighborFinset v := by
    ext ⟨u', v'⟩; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_product,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
    hdegC, isRegularOfDegree_prismLex hm]
  ring

end Definitions

/-! ### 2. Connectivity & Exact Diameter -/

section ConnectivityAndDiameter

private def finNorm (r : ℕ) (x : Fin r) : ℕ := min x.val (r - x.val)

private lemma finNorm_add_le {r : ℕ} (x y : Fin r) :
    finNorm r (x + y) ≤ finNorm r x + finNorm r y := by
  simp only [finNorm, Fin.val_add]
  have hx := x.isLt; have hy := y.isLt
  by_cases hsum : x.val + y.val < r
  · rw [Nat.mod_eq_of_lt hsum]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma finNorm_neg {m : ℕ} (x : Fin (m + 2)) :
    finNorm (m + 2) (-x) = finNorm (m + 2) x := by
  simp only [finNorm]
  by_cases hx0 : x.val = 0
  · have h0 : x = 0 := Fin.ext hx0; subst h0; simp
  · have hneg : (-x).val = m + 2 - x.val := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx0 (Fin.ext_iff.mp h)))]
    rw [hneg, Nat.sub_sub_self x.isLt.le, min_comm]

private lemma finNorm_sub_le_walk_length {m : ℕ} {u v : Fin (m + 2)}
    (w : (SimpleGraph.cycleGraph (m + 2)).Walk u v) :
    finNorm (m + 2) (v - u) ≤ w.length := by
  induction w with
  | nil => simp [finNorm]
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.cycleGraph_adj] at hadj
    have h1 : finNorm (m + 2) (1 : Fin (m + 2)) = 1 := by simp [finNorm]
    have hstep : finNorm (m + 2) (b - a) = 1 := by
      rcases hadj with h | h
      · rw [show b - a = -(a - b) by abel, finNorm_neg, h, h1]
      · rw [h, h1]
    have htri : finNorm (m + 2) (c - a) ≤
        finNorm (m + 2) (c - b) + finNorm (m + 2) (b - a) := by
      rw [show c - a = (c - b) + (b - a) by abel]; exact finNorm_add_le (c - b) (b - a)
    rw [SimpleGraph.Walk.length_cons]; omega

private lemma cycleGraph_edist_add_nat_le {m : ℕ} (a : Fin (m + 2)) (k : ℕ) :
    (SimpleGraph.cycleGraph (m + 2)).edist a (a + Fin.ofNat (m + 2) k) ≤ (k : ℕ∞) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : Fin.ofNat (m + 2) (k + 1) = Fin.ofNat (m + 2) k + 1 := by
      ext; simp [Fin.val_add, Nat.add_mod]
    have hadj : (SimpleGraph.cycleGraph (m + 2)).Adj (a + Fin.ofNat (m + 2) k)
        (a + Fin.ofNat (m + 2) (k + 1)) := by
      rw [SimpleGraph.cycleGraph_adj]; right; rw [hsucc, sub_eq_iff_eq_add]; abel
    calc (SimpleGraph.cycleGraph (m + 2)).edist a (a + Fin.ofNat (m + 2) (k + 1))
        ≤ (SimpleGraph.cycleGraph (m + 2)).edist a (a + Fin.ofNat (m + 2) k) +
            (SimpleGraph.cycleGraph (m + 2)).edist (a + Fin.ofNat (m + 2) k)
              (a + Fin.ofNat (m + 2) (k + 1)) := SimpleGraph.edist_triangle
      _ ≤ (k : ℕ∞) + 1 := add_le_add ih (SimpleGraph.edist_le hadj.toWalk)
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma cycleGraph_edist_le_half {m : ℕ} (a b : Fin (m + 2)) :
    (SimpleGraph.cycleGraph (m + 2)).edist a b ≤ (((m + 2) / 2 : ℕ) : ℕ∞) := by
  have hof : ∀ x y : Fin (m + 2), x + Fin.ofNat (m + 2) (y - x).val = y := fun x y ↦ by
    have h : Fin.ofNat (m + 2) (y - x).val = y - x := Fin.ext (Nat.mod_eq_of_lt (y - x).isLt)
    rw [h]; abel
  have h1 : (SimpleGraph.cycleGraph (m + 2)).edist a b ≤ ((b - a).val : ℕ∞) := by
    simpa [hof a b] using cycleGraph_edist_add_nat_le a (b - a).val
  have h2 : (SimpleGraph.cycleGraph (m + 2)).edist a b ≤ ((a - b).val : ℕ∞) := by
    rw [SimpleGraph.edist_comm]; simpa [hof b a] using cycleGraph_edist_add_nat_le b (a - b).val
  by_cases hab : a = b
  · subst hab; simp
  · have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hneg : (a - b).val = (m + 2) - (b - a).val := by
      rw [show a - b = -(b - a) by abel, Fin.val_neg]; simp [hne]
    have hlt := (b - a).isLt
    rcases le_total (b - a).val (a - b).val with hba | hab'
    · exact h1.trans (Nat.cast_le.mpr (by omega))
    · exact h2.trans (Nat.cast_le.mpr (by omega))

private lemma walk_bounce_two {V : Type*} {G : SimpleGraph V} {x x' y : V}
    (h : G.Adj x x') (w : G.Walk x y) (k : ℕ) :
    ∃ w' : G.Walk x y, w'.length = w.length + 2 * k := by
  induction k with
  | zero => exact ⟨w, by simp⟩
  | succ k ih =>
    obtain ⟨w', hw'⟩ := ih
    exact ⟨.cons h (.cons h.symm w'), by simp [hw']; omega⟩

private lemma prismGraph_three_adj_next (x : Fin 3 × Bool) :
    (SimpleGraph.prismGraph 3).Adj x (x.1 + 1, x.2) := by
  cases hx : x.2 <;> simp [hx, SimpleGraph.cycleGraph_adj]

private lemma prismGraph_three_adj_flip (x : Fin 3 × Bool) :
    (SimpleGraph.prismGraph 3).Adj x (x.1, !x.2) := by
  cases hx : x.2 <;> simp [hx]

private lemma prismGraph_three_adj_of_ne_fst {a c : Fin 3} (hac : a ≠ c) (b : Bool) :
    (SimpleGraph.prismGraph 3).Adj (a, b) (c, b) := by
  rw [SimpleGraph.prismGraph_adj]
  left
  refine ⟨?_, rfl⟩
  cases b <;> fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | decide

private lemma exists_walk_prismGraph_three_3_and_4 (x y : Fin 3 × Bool) :
    (∃ w : (SimpleGraph.prismGraph 3).Walk x y, w.length = 3) ∧
      (∃ w : (SimpleGraph.prismGraph 3).Walk x y, w.length = 4) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  by_cases hac : a = c <;> by_cases hbd : b = d
  · subst hac; subst hbd
    have h1 := prismGraph_three_adj_next (a, b)
    have h2 := prismGraph_three_adj_next (a + 1, b)
    have h3 : (SimpleGraph.prismGraph 3).Adj (a + 1 + 1, b) (a, b) := by
      have ha : (a + 1 + 1) + 1 = a := by fin_cases a <;> decide
      simpa [ha] using prismGraph_three_adj_next (a + 1 + 1, b)
    refine ⟨⟨.cons h1 (.cons h2 h3.toWalk), rfl⟩, ?_⟩
    simpa using walk_bounce_two h1 (.nil) 2
  · subst hac
    have hd : d = !b := by cases b <;> cases d <;> simp_all
    subst hd
    have hflip := prismGraph_three_adj_flip (a, b)
    have h1 := prismGraph_three_adj_next (a, !b)
    have h2 := prismGraph_three_adj_next (a + 1, !b)
    have h3 : (SimpleGraph.prismGraph 3).Adj (a + 1 + 1, !b) (a, !b) := by
      have ha : (a + 1 + 1) + 1 = a := by fin_cases a <;> decide
      simpa [ha] using prismGraph_three_adj_next (a + 1 + 1, !b)
    refine ⟨?_, ⟨.cons hflip (.cons h1 (.cons h2 h3.toWalk)), rfl⟩⟩
    simpa using walk_bounce_two hflip hflip.toWalk 1
  · subst hbd
    have h1 := prismGraph_three_adj_of_ne_fst hac b
    let e : Fin 3 := -(a + c)
    have hea : a ≠ e := by fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | decide
    have hec : e ≠ c := by fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | decide
    have h2 := prismGraph_three_adj_of_ne_fst hea b
    have h3 := prismGraph_three_adj_of_ne_fst hec b
    refine ⟨?_, ?_⟩
    · simpa using walk_bounce_two h1 h1.toWalk 1
    · simpa using walk_bounce_two h2 (.cons h2 h3.toWalk) 1
  · have hd : d = !b := by cases b <;> cases d <;> simp_all
    subst hd
    have h1 := prismGraph_three_adj_of_ne_fst hac b
    have hflip := prismGraph_three_adj_flip (c, b)
    let e : Fin 3 := -(a + c)
    have hea : a ≠ e := by fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | decide
    have hec : e ≠ c := by fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | decide
    have h2 := prismGraph_three_adj_of_ne_fst hea b
    have h3 := prismGraph_three_adj_of_ne_fst hec b
    refine ⟨⟨.cons h2 (.cons h3 hflip.toWalk), rfl⟩, ?_⟩
    simpa using walk_bounce_two h1 (.cons h1 hflip.toWalk) 1

private lemma exists_walk_prismGraph_three_len (x y : Fin 3 × Bool) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ w : (SimpleGraph.prismGraph 3).Walk x y, w.length = ℓ := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 3 := ⟨ℓ - 3, by omega⟩
  clear hℓ
  induction k using Nat.twoStepInduction with
  | zero => exact (exists_walk_prismGraph_three_3_and_4 x y).1
  | one => exact (exists_walk_prismGraph_three_3_and_4 x y).2
  | more k ih _ =>
    obtain ⟨w, hw⟩ := ih
    simpa [hw] using walk_bounce_two (prismGraph_three_adj_next x) w 1

private lemma exists_walk_prismLex_of_walk {m : ℕ} {x y : Fin 3 × Bool}
    (w : (SimpleGraph.prismGraph 3).Walk x y) (hw : 1 ≤ w.length) (i j : Fin m) :
    ∃ w' : (prismLex m).Walk (x, i) (y, j), w'.length = w.length := by
  induction w generalizing i with
  | nil => simp at hw
  | @cons x z y h q ih =>
    cases q with
    | nil => exact ⟨(prismLex_adj.mpr h).toWalk, rfl⟩
    | @cons z z' y hq q' =>
      obtain ⟨w', hw'⟩ := ih (by simp) i
      exact ⟨.cons (prismLex_adj.mpr h) w', by simp [hw']⟩

private def walkTensorProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {u₁ u₂ : V} {v₁ v₂ : W} (w₁ : G.Walk u₁ u₂) (w₂ : H.Walk v₁ v₂)
    (hlen : w₁.length = w₂.length) :
    (G.tensorProd H).Walk (u₁, v₁) (u₂, v₂) :=
  match w₁, w₂ with
  | .nil, .nil => .nil
  | .cons h₁ q₁, .cons h₂ q₂ =>
    .cons (SimpleGraph.tensorProd_adj.mpr ⟨h₁, h₂⟩)
      (walkTensorProd q₁ q₂ (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega))
  | .nil, .cons _ _ => by simp at hlen
  | .cons _ _, .nil => by simp at hlen

private lemma walkTensorProd_length {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {u₁ u₂ : V} {v₁ v₂ : W} (w₁ : G.Walk u₁ u₂) (w₂ : H.Walk v₁ v₂)
    (hlen : w₁.length = w₂.length) :
    (walkTensorProd w₁ w₂ hlen).length = w₁.length := by
  induction w₁ generalizing v₁ w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | @cons u₁ u' u₂ h₁ q₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | @cons v₁ v' v₂ h₂ q₂ =>
      simp only [walkTensorProd, SimpleGraph.Walk.length_cons]
      rw [ih q₂ (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)]

private lemma exists_walk_tensorPrismLex_le_half {r m : ℕ} (hr : 8 ≤ r) (heven : Even r)
    (x y : Fin r × ((Fin 3 × Bool) × Fin m)) :
    ∃ w : (tensorPrismLex r m).Walk x y, w.length ≤ r / 2 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  obtain ⟨h, hr_eq⟩ : ∃ h, r' + 2 = 2 * h :=
    ⟨(r' + 2) / 2, by obtain ⟨k, hk⟩ := heven; omega⟩
  have hh4 : 4 ≤ h := by omega
  have hC : (SimpleGraph.cycleGraph (r' + 2)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one
  obtain ⟨w₀, hw₀⟩ := hC.exists_walk_length_eq_dist x.1 y.1
  have hd_le : w₀.length ≤ h := by
    have hed : (w₀.length : ℕ∞) = (SimpleGraph.cycleGraph (r' + 2)).edist x.1 y.1 := by
      rw [hw₀, (hC x.1 y.1).coe_dist_eq_edist]
    have hhalf := cycleGraph_edist_le_half (m := r') x.1 y.1
    have hle : (w₀.length : ℕ∞) ≤ (h : ℕ∞) := by
      rw [hed, show h = (r' + 2) / 2 by omega]; exact hhalf
    exact Nat.cast_le.mp hle
  let ℓ : ℕ := if (h - w₀.length) % 2 = 0 then h else h - 1
  have hℓ3 : 3 ≤ ℓ := by dsimp [ℓ]; split_ifs <;> omega
  have hℓh : ℓ ≤ h := by dsimp [ℓ]; split_ifs <;> omega
  have hdℓ : w₀.length ≤ ℓ := by
    dsimp [ℓ]; split_ifs with hp
    · exact hd_le
    · have hne : w₀.length ≠ h := fun heq ↦ hp (by simp [heq])
      omega
  have hev : (ℓ - w₀.length) % 2 = 0 := by
    dsimp [ℓ]; split_ifs with hp
    · exact hp
    · omega
  have hadjC : (SimpleGraph.cycleGraph (r' + 2)).Adj x.1 (x.1 + 1) := by
    rw [SimpleGraph.cycleGraph_adj]; right; exact add_sub_cancel_left x.1 1
  obtain ⟨w₁, hw₁⟩ := walk_bounce_two hadjC w₀ ((ℓ - w₀.length) / 2)
  have hw₁_eq : w₁.length = ℓ := by omega
  obtain ⟨wP, hwP⟩ := exists_walk_prismGraph_three_len x.2.1 y.2.1 hℓ3
  obtain ⟨w₂, hw₂⟩ := exists_walk_prismLex_of_walk wP (by omega) x.2.2 y.2.2
  have hlen : w₁.length = w₂.length := by omega
  rw [tensorPrismLex_def]
  refine ⟨(walkTensorProd w₁ w₂ hlen).copy rfl rfl, ?_⟩
  rw [SimpleGraph.Walk.length_copy, walkTensorProd_length]
  omega

/-- For even `8 ≤ r` and `1 ≤ m`, `tensorPrismLex r m` is connected. -/
theorem connected_tensorPrismLex {r m : ℕ} (hr : 8 ≤ r) (heven : Even r) (hm : 1 ≤ m) :
    (tensorPrismLex r m).Connected := by
  have : Nonempty (Fin r × ((Fin 3 × Bool) × Fin m)) :=
    ⟨(⟨0, by omega⟩, ((0, false), ⟨0, hm⟩))⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨w, _⟩ := exists_walk_tensorPrismLex_le_half hr heven x y
  exact ⟨w⟩

/-- For even `8 ≤ r` and `1 ≤ m`, the diameter of `tensorPrismLex r m` equals `r / 2`. -/
theorem diam_tensorPrismLex {r m : ℕ} (hr : 8 ≤ r) (heven : Even r) (hm : 1 ≤ m) :
    (tensorPrismLex r m).diam = r / 2 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have hUpper : (tensorPrismLex (r' + 2) m).ediam ≤ (((r' + 2) / 2 : ℕ) : ℕ∞) := by
    refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
    obtain ⟨w, hw⟩ := exists_walk_tensorPrismLex_le_half hr heven x y
    exact (SimpleGraph.edist_le w).trans (Nat.cast_le.mpr hw)
  have hLower : (((r' + 2) / 2 : ℕ) : ℕ∞) ≤ (tensorPrismLex (r' + 2) m).ediam := by
    let v₀ : Fin (r' + 2) := ⟨(r' + 2) / 2, by omega⟩
    let x₀ : (Fin 3 × Bool) × Fin m := ((0, false), ⟨0, hm⟩)
    let proj : tensorPrismLex (r' + 2) m →g SimpleGraph.cycleGraph (r' + 2) :=
      { toFun := Prod.fst, map_rel' := fun h ↦ (tensorPrismLex_adj.mp h).1 }
    have hnorm : finNorm (r' + 2) (v₀ - 0) = (r' + 2) / 2 := by
      rw [sub_zero]; simp only [finNorm, v₀]; omega
    have hed :
        (((r' + 2) / 2 : ℕ) : ℕ∞) ≤ (tensorPrismLex (r' + 2) m).edist (0, x₀) (v₀, x₀) := by
      rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
      rintro _ ⟨p, rfl⟩
      have hlen := finNorm_sub_le_walk_length (m := r') (p.map proj)
      dsimp [proj] at hlen
      rw [SimpleGraph.Walk.length_map, hnorm] at hlen
      exact Nat.cast_le.mpr hlen
    exact hed.trans SimpleGraph.edist_le_ediam
  simp [SimpleGraph.diam, le_antisymm hUpper hLower]

end ConnectivityAndDiameter

end Papers.arxiv_2107_14421
