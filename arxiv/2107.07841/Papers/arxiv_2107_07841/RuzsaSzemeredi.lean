module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07841.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2107_07841.RuzsaSzemerediPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ruzsa-Szemerédi Graphs with Near-Perfect Matchings

Formalization of Section 3.2.1 (`lem:inducedproof` and `thm:RSgraphdense+perfect`,
main.tex:298–372) of Christian Konrad and Kheeran K. Naidu, *On Two-Pass Streaming Algorithms
for Maximum Bipartite Matching* (`arXiv:2107.07841`), extending Goel–Kapralov–Khanna's
Ruzsa-Szemerédi graph construction with symmetric disjoint matchings `M_I'` so that every pair
`M_I ∪ M_I'` forms a near-perfect matching while preserving the induced-matching property.

## Main definitions

- `RSVertex`: vertex space `[m²]^m = Fin m → Fin (m ^ 2)` of cardinality `N = m^(2m)`.
- `rsSubvecSum`, `rsIsRed`, `rsIsBlue`: layer sum and strip colouring of `[m²]^m`.
- `goelMatching`, `symMatching`: Goel et al.'s induced matching `M_I` and Konrad–Naidu's
  symmetric counterpart `M_I'`.

## Main results

- `no_edge_M_induced_by_M'`: Lemma (`lem:inducedproof`, main.tex:353–366).
- `exists_ruzsaSzemeredi_near_perfect_matchings`: Theorem (`thm:RSgraphdense+perfect`,
  main.tex:370–372), proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_07841

/-! ### 1. Vertex Space, Strip Colouring, and Matchings `M_I`, `M_I'` -/

/-- Vertex type `[m²]^m` of Goel et al.'s Ruzsa-Szemerédi graph construction
(main.tex:306). -/
abbrev RSVertex (m : ℕ) : Type := Fin m → Fin (m ^ 2)

/-- Cardinality of `RSVertex m` is `m ^ (2 * m)`. -/
theorem card_rsVertex (m : ℕ) : Fintype.card (RSVertex m) = m ^ (2 * m) := by
  simp only [RSVertex, Fintype.card_fun, Fintype.card_fin, ← pow_mul]

/-- The `1`-norm `∑_{i ∈ I} x_i` of the subvector of `x` indexed by `I ⊆ Fin m`
(main.tex:323). -/
@[expose]
def rsSubvecSum {m : ℕ} (I : Finset (Fin m)) (x : RSVertex m) : ℕ :=
  ∑ i ∈ I, (x i).val

/-- Red strips `R = ⋃_k [k w, k w + a)` where `w = 2a + 2b` (main.tex:310). -/
@[expose]
def rsIsRed (a b s : ℕ) : Prop :=
  s % (2 * a + 2 * b) < a

/-- Blue strips `B = ⋃_k [k w + a + b, k w + 2a + b)` where `w = 2a + 2b`
(main.tex:312). -/
@[expose]
def rsIsBlue (a b s : ℕ) : Prop :=
  a + b ≤ s % (2 * a + 2 * b) ∧ s % (2 * a + 2 * b) < 2 * a + b

instance (a b s : ℕ) : Decidable (rsIsRed a b s) := by
  unfold rsIsRed; infer_instance

instance (a b s : ℕ) : Decidable (rsIsBlue a b s) := by
  unfold rsIsBlue; infer_instance

private theorem natAbs_sub_comm (x y : ℤ) : Int.natAbs (x - y) = Int.natAbs (y - x) := by
  rw [← Int.natAbs_neg, neg_sub]

/-- Red and blue strips are disjoint. -/
theorem rsIsRed_not_rsIsBlue {a b s : ℕ} (hr : rsIsRed a b s) (hb : rsIsBlue a b s) : False := by
  unfold rsIsRed at hr
  unfold rsIsBlue at hb
  omega

/-- Any blue layer and any red layer are separated by strictly more than `b`
(Equation `eq:vec_strip_separate`, main.tex:359). -/
theorem rs_blue_red_sep {a b s₁ s₂ : ℕ} (h1 : rsIsBlue a b s₁) (h2 : rsIsRed a b s₂) :
    b < Int.natAbs ((s₁ : ℤ) - (s₂ : ℤ)) := by
  unfold rsIsBlue at h1
  unfold rsIsRed at h2
  set w := 2 * a + 2 * b
  have hw : 0 < w := by omega
  have hq1 : s₁ = w * (s₁ / w) + s₁ % w := (Nat.div_add_mod s₁ w).symm
  have hq2 : s₂ = w * (s₂ / w) + s₂ % w := (Nat.div_add_mod s₂ w).symm
  by_cases hle : s₂ / w ≤ s₁ / w
  · have hdiff : b < s₁ - s₂ := by
      have : w * (s₂ / w) ≤ w * (s₁ / w) := Nat.mul_le_mul_left w hle
      omega
    omega
  · have hlt : s₁ / w + 1 ≤ s₂ / w := by omega
    have hdiff : b < s₂ - s₁ := by
      have hmul : w * (s₁ / w + 1) ≤ w * (s₂ / w) := Nat.mul_le_mul_left w hlt
      have hadd : w * (s₁ / w + 1) = w * (s₁ / w) + w := by ring
      omega
    omega

/-- Predicate that every coordinate of `x : RSVertex m` exceeds `step`
(main.tex:336: "each coordinate greater than `2/δ + 1`"). -/
@[expose]
def rsAllCoordsGt {m : ℕ} (step : ℕ) (x : RSVertex m) : Prop :=
  ∀ i : Fin m, step < (x i).val

instance {m : ℕ} (step : ℕ) (x : RSVertex m) : Decidable (rsAllCoordsGt step x) := by
  unfold rsAllCoordsGt; infer_instance

/-- Vector shift `x - step · 1_I` in `RSVertex m` (truncated at `0` outside the active domain;
exact when `rsAllCoordsGt step x`). -/
@[expose]
def rsShiftVec {m : ℕ} (step : ℕ) (I : Finset (Fin m)) (x : RSVertex m) : RSVertex m :=
  fun i => ⟨(x i).val - if i ∈ I then step else 0,
    lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩

/-- Shifting a vector with all coordinates `> step` decreases its `I`-subvector sum by
`step * I.card`. -/
theorem rsSubvecSum_shiftVec {m : ℕ} {step : ℕ} {I : Finset (Fin m)} {x : RSVertex m}
    (hx : rsAllCoordsGt step x) :
    rsSubvecSum I (rsShiftVec step I x) + step * I.card = rsSubvecSum I x := by
  simp only [rsSubvecSum, rsShiftVec]
  have hterm : ∀ i ∈ I, ((x i).val - step) + step = (x i).val := fun i _ => by
    have := hx i; omega
  calc (∑ i ∈ I, ((x i).val - if i ∈ I then step else 0)) + step * I.card
      = (∑ i ∈ I, ((x i).val - step)) + ∑ _i ∈ I, step := by
          congr 1
          · exact Finset.sum_congr rfl fun i hi => by simp [hi]
          · simp [Nat.mul_comm]
    _ = ∑ i ∈ I, (((x i).val - step) + step) := (Finset.sum_add_distrib).symm
    _ = ∑ i ∈ I, (x i).val := Finset.sum_congr rfl hterm

/-- `rsShiftVec step I` is injective on vectors satisfying `rsAllCoordsGt step`. -/
theorem rsShiftVec_injOn {m : ℕ} (step : ℕ) (I : Finset (Fin m)) :
    Set.InjOn (rsShiftVec step I) {x : RSVertex m | rsAllCoordsGt step x} := by
  intro x hx y hy hEq
  ext i
  have hi : (rsShiftVec step I x i).val = (rsShiftVec step I y i).val :=
    congrArg (fun f => (f i).val) hEq
  simp only [rsShiftVec] at hi
  have hx' := hx i
  have hy' := hy i
  split_ifs at hi <;> omega

/-- Shifting a blue vector by `step * b = a + b` produces a red vector. -/
theorem rsIsRed_shiftVec {m a b step : ℕ} {I : Finset (Fin m)} {x : RSVertex m}
    (hx : rsAllCoordsGt step x) (hI : I.card = b) (hstep : step * b = a + b)
    (hblue : rsIsBlue a b (rsSubvecSum I x)) :
    rsIsRed a b (rsSubvecSum I (rsShiftVec step I x)) := by
  have hsum := rsSubvecSum_shiftVec (I := I) hx
  rw [hI, hstep] at hsum
  unfold rsIsBlue at hblue
  unfold rsIsRed
  set w := 2 * a + 2 * b
  set s := rsSubvecSum I x
  set r := rsSubvecSum I (rsShiftVec step I x)
  have hdiv : s = w * (s / w) + s % w := (Nat.div_add_mod s w).symm
  have hr_eq : r = w * (s / w) + (s % w - (a + b)) := by omega
  have hmod : r % w = s % w - (a + b) := by
    rw [hr_eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- Goel et al.'s induced matching `M_I` for parameters `(K, ℓ)` (`m = 6 K ℓ`, `a = 2 K ℓ`,
`b = ℓ`, `step = 2 K + 1`, `δ = 1 / K`) (main.tex:336–338). -/
@[expose]
def goelMatching (K ℓ : ℕ) (I : Finset (Fin (6 * K * ℓ))) :
    Finset (RSVertex (6 * K * ℓ) × RSVertex (6 * K * ℓ)) :=
  (Finset.univ.filter fun x : RSVertex (6 * K * ℓ) =>
      rsIsBlue (2 * K * ℓ) ℓ (rsSubvecSum I x) ∧ rsAllCoordsGt (2 * K + 1) x).image
    fun x => (x, rsShiftVec (2 * K + 1) I x)

/-- Konrad–Naidu's symmetric matching `M_I'` obtained by swapping the sides of `M_I`
(main.tex:346–347). -/
@[expose]
def symMatching (K ℓ : ℕ) (I : Finset (Fin (6 * K * ℓ))) :
    Finset (RSVertex (6 * K * ℓ) × RSVertex (6 * K * ℓ)) :=
  (goelMatching K ℓ I).map ⟨Prod.swap, Prod.swap_injective⟩

/-- `|M_I'| = |M_I|` by symmetry (main.tex:349). -/
theorem card_symMatching_eq (K ℓ : ℕ) (I : Finset (Fin (6 * K * ℓ))) :
    (symMatching K ℓ I).card = (goelMatching K ℓ I).card :=
  Finset.card_map _

/-- Membership characterization of `goelMatching K ℓ I`. -/
theorem mem_goelMatching_iff {K ℓ : ℕ} {I : Finset (Fin (6 * K * ℓ))}
    {e : RSVertex (6 * K * ℓ) × RSVertex (6 * K * ℓ)} :
    e ∈ goelMatching K ℓ I ↔
      rsIsBlue (2 * K * ℓ) ℓ (rsSubvecSum I e.1) ∧
        rsAllCoordsGt (2 * K + 1) e.1 ∧
        e.2 = rsShiftVec (2 * K + 1) I e.1 := by
  simp only [goelMatching, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨hblue, hgt⟩, hEq⟩
    cases hEq
    exact ⟨hblue, hgt, rfl⟩
  · rintro ⟨hblue, hgt, h2⟩
    exact ⟨e.1, ⟨hblue, hgt⟩, Prod.ext rfl h2.symm⟩

/-- Membership characterization of `symMatching K ℓ I`. -/
theorem mem_symMatching_iff {K ℓ : ℕ} {I : Finset (Fin (6 * K * ℓ))}
    {e : RSVertex (6 * K * ℓ) × RSVertex (6 * K * ℓ)} :
    e ∈ symMatching K ℓ I ↔
      rsIsBlue (2 * K * ℓ) ℓ (rsSubvecSum I e.2) ∧
        rsAllCoordsGt (2 * K + 1) e.2 ∧
        e.1 = rsShiftVec (2 * K + 1) I e.2 := by
  simp only [symMatching, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e', he', hEq⟩
    have h := mem_goelMatching_iff.mp he'
    cases hEq
    exact h
  · intro h
    exact ⟨(e.2, e.1), mem_goelMatching_iff.mpr h, Prod.ext rfl rfl⟩

/-- `goelMatching K ℓ I` is a matching in any graph containing it. -/
theorem goelMatching_isMatching {K ℓ : ℕ} {I : Finset (Fin (6 * K * ℓ))}
    {G : BipartiteGraph (RSVertex (6 * K * ℓ)) (RSVertex (6 * K * ℓ))}
    (hsub : goelMatching K ℓ I ⊆ G.edges) : G.IsMatching (goelMatching K ℓ I) := by
  rw [BipartiteGraph.isMatching_iff]
  refine ⟨hsub, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ ha
    have hm1 := mem_goelMatching_iff.mp h₁
    have hm2 := mem_goelMatching_iff.mp h₂
    exact Prod.ext ha (by rw [hm1.2.2, hm2.2.2, ha])
  · intro e₁ h₁ e₂ h₂ hb
    have hm1 := mem_goelMatching_iff.mp h₁
    have hm2 := mem_goelMatching_iff.mp h₂
    have ha : e₁.1 = e₂.1 := rsShiftVec_injOn (2 * K + 1) I hm1.2.1 hm2.2.1
      (by rw [← hm1.2.2, ← hm2.2.2, hb])
    exact Prod.ext ha hb

/-- `symMatching K ℓ I` is a matching in any graph containing it. -/
theorem symMatching_isMatching {K ℓ : ℕ} {I : Finset (Fin (6 * K * ℓ))}
    {G : BipartiteGraph (RSVertex (6 * K * ℓ)) (RSVertex (6 * K * ℓ))}
    (hsub : symMatching K ℓ I ⊆ G.edges) : G.IsMatching (symMatching K ℓ I) := by
  rw [BipartiteGraph.isMatching_iff]
  refine ⟨hsub, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ ha
    have hm1 := mem_symMatching_iff.mp h₁
    have hm2 := mem_symMatching_iff.mp h₂
    have hb : e₁.2 = e₂.2 := rsShiftVec_injOn (2 * K + 1) I hm1.2.1 hm2.2.1
      (by rw [← hm1.2.2, ← hm2.2.2, ha])
    exact Prod.ext ha hb
  · intro e₁ h₁ e₂ h₂ hb
    have hm1 := mem_symMatching_iff.mp h₁
    have hm2 := mem_symMatching_iff.mp h₂
    exact Prod.ext (by rw [hm1.2.2, hm2.2.2, hb]) hb

/-- `M_I` and `M_I'` are vertex-disjoint (hence edge-disjoint and `M_I ∪ M_I'` is a matching)
(main.tex:351). -/
theorem goelMatching_symMatching_vertex_disjoint {K ℓ : ℕ} {I : Finset (Fin (6 * K * ℓ))}
    (hI : I.card = ℓ) :
    Disjoint (BipartiteGraph.leftVerts (goelMatching K ℓ I))
      (BipartiteGraph.leftVerts (symMatching K ℓ I)) ∧
    Disjoint (BipartiteGraph.rightVerts (goelMatching K ℓ I))
      (BipartiteGraph.rightVerts (symMatching K ℓ I)) := by
  have hstep : (2 * K + 1) * ℓ = 2 * K * ℓ + ℓ := by ring
  constructor
  · rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨y₁, hy₁⟩ := BipartiteGraph.mem_leftVerts_iff.mp h1
    obtain ⟨y₂, hy₂⟩ := BipartiteGraph.mem_leftVerts_iff.mp h2
    have hblue : rsIsBlue (2 * K * ℓ) ℓ (rsSubvecSum I x) := (mem_goelMatching_iff.mp hy₁).1
    have hsym := mem_symMatching_iff.mp hy₂
    dsimp only at hsym
    have hred : rsIsRed (2 * K * ℓ) ℓ (rsSubvecSum I x) := by
      rw [hsym.2.2]
      exact rsIsRed_shiftVec hsym.2.1 hI hstep hsym.1
    exact rsIsRed_not_rsIsBlue hred hblue
  · rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨x₁, hx₁⟩ := BipartiteGraph.mem_rightVerts_iff.mp h1
    obtain ⟨x₂, hx₂⟩ := BipartiteGraph.mem_rightVerts_iff.mp h2
    have hgoel := mem_goelMatching_iff.mp hx₁
    dsimp only at hgoel
    have hblue : rsIsBlue (2 * K * ℓ) ℓ (rsSubvecSum I y) := (mem_symMatching_iff.mp hx₂).1
    have hred : rsIsRed (2 * K * ℓ) ℓ (rsSubvecSum I y) := by
      rw [hgoel.2.2]
      exact rsIsRed_shiftVec hgoel.2.1 hI hstep hgoel.1
    exact rsIsRed_not_rsIsBlue hred hblue

/-! ### 2. Lemma `lem:inducedproof`: Mutual Induced-Matching Separation -/

private theorem subvecSum_diff_eq {m step : ℕ} {I J : Finset (Fin m)} {x : RSVertex m}
    (hx : rsAllCoordsGt step x) :
    Int.natAbs ((rsSubvecSum J x : ℤ) - (rsSubvecSum J (rsShiftVec step I x) : ℤ)) =
      step * (I ∩ J).card := by
  have hsum : rsSubvecSum J (rsShiftVec step I x) + step * (I ∩ J).card = rsSubvecSum J x := by
    simp only [rsSubvecSum, rsShiftVec]
    have hcard : step * (I ∩ J).card = ∑ i ∈ J, if i ∈ I then step else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_comm, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hx i
    split_ifs <;> omega
  omega

/-- **Lemma (`lem:inducedproof`, main.tex:353–366)**: For any `K ≥ 3` (`δ = 1 / K < 2 / 5`)
and index sets `I, J ⊆ Fin (6 K ℓ)` with `|I| = |J| = ℓ` and
`|I ∩ J| ≤ (5 δ / 12) (δ m / 6) = (5 / (12 K)) ℓ`, no edge of `M_I` has its left endpoint in
`A(M_J')` and its right endpoint in `B(M_J')`. -/
theorem no_edge_M_induced_by_M' {K ℓ : ℕ} (hK : 3 ≤ K)
    {I J : Finset (Fin (6 * K * ℓ))} (hJ : J.card = ℓ)
    (hinter : ((I ∩ J).card : ℝ) ≤ (5 / (12 * (K : ℝ))) * (ℓ : ℝ))
    {a b : RSVertex (6 * K * ℓ)} (he : (a, b) ∈ goelMatching K ℓ I) :
    ¬ (a ∈ BipartiteGraph.leftVerts (symMatching K ℓ J) ∧
        b ∈ BipartiteGraph.rightVerts (symMatching K ℓ J)) := by
  rintro ⟨ha, hb⟩
  have hstep : (2 * K + 1) * ℓ = 2 * K * ℓ + ℓ := by ring
  obtain ⟨y₁, hy₁⟩ := BipartiteGraph.mem_leftVerts_iff.mp ha
  obtain ⟨x₂, hx₂⟩ := BipartiteGraph.mem_rightVerts_iff.mp hb
  have hsym₁ := mem_symMatching_iff.mp hy₁
  dsimp only at hsym₁
  have hredA : rsIsRed (2 * K * ℓ) ℓ (rsSubvecSum J a) := by
    rw [hsym₁.2.2]
    exact rsIsRed_shiftVec hsym₁.2.1 hJ hstep hsym₁.1
  have hblueB : rsIsBlue (2 * K * ℓ) ℓ (rsSubvecSum J b) := (mem_symMatching_iff.mp hx₂).1
  have hsep : ℓ < Int.natAbs ((rsSubvecSum J b : ℤ) - (rsSubvecSum J a : ℤ)) :=
    rs_blue_red_sep hblueB hredA
  have hmI := mem_goelMatching_iff.mp he
  dsimp only at hmI
  have hdiff : Int.natAbs ((rsSubvecSum J b : ℤ) - (rsSubvecSum J a : ℤ)) =
      (2 * K + 1) * (I ∩ J).card := by
    rw [natAbs_sub_comm, hmI.2.2]
    exact subvecSum_diff_eq hmI.2.1
  rw [hdiff] at hsep
  have hbound : (((2 * K + 1) * (I ∩ J).card : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
    have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
    have hmul : ((2 * K + 1 : ℕ) : ℝ) * ((I ∩ J).card : ℝ) ≤
        ((2 * (K : ℝ) + 1) * (5 / (12 * (K : ℝ)))) * (ℓ : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ 2 * (K : ℝ) + 1 := by positivity
      calc ((2 * K + 1 : ℕ) : ℝ) * ((I ∩ J).card : ℝ)
          = (2 * (K : ℝ) + 1) * ((I ∩ J).card : ℝ) := by push_cast; ring
        _ ≤ (2 * (K : ℝ) + 1) * ((5 / (12 * (K : ℝ))) * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hinter hnonneg
        _ = ((2 * (K : ℝ) + 1) * (5 / (12 * (K : ℝ)))) * (ℓ : ℝ) := by ring
    have hcoef : (2 * (K : ℝ) + 1) * (5 / (12 * (K : ℝ))) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]
      linarith
    calc (((2 * K + 1) * (I ∩ J).card : ℕ) : ℝ)
        = ((2 * K + 1 : ℕ) : ℝ) * ((I ∩ J).card : ℝ) := by push_cast; rfl
      _ ≤ ((2 * (K : ℝ) + 1) * (5 / (12 * (K : ℝ)))) * (ℓ : ℝ) := hmul
      _ ≤ 1 * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
      _ = (ℓ : ℝ) := one_mul _
  have hsepR : (ℓ : ℝ) < (((2 * K + 1) * (I ∩ J).card : ℕ) : ℝ) := by exact_mod_cast hsep
  linarith

/-- Full mutual induced-matching separation for all four combinations `(M_I, M_J)`,
`(M_I, M_J')`, `(M_I', M_J)`, `(M_I', M_J')` whenever `|I ∩ J| ≤ (5 / (12 K)) ℓ`. -/
theorem rs_cross_no_induced {K ℓ : ℕ} (hK : 3 ≤ K)
    {I J : Finset (Fin (6 * K * ℓ))} (hJ : J.card = ℓ)
    (hinter : ((I ∩ J).card : ℝ) ≤ (5 / (12 * (K : ℝ))) * (ℓ : ℝ))
    {a b : RSVertex (6 * K * ℓ)} (he : (a, b) ∈ goelMatching K ℓ I ∪ symMatching K ℓ I) :
    ¬ (a ∈ BipartiteGraph.leftVerts (goelMatching K ℓ J) ∧
        b ∈ BipartiteGraph.rightVerts (goelMatching K ℓ J)) ∧
    ¬ (a ∈ BipartiteGraph.leftVerts (symMatching K ℓ J) ∧
        b ∈ BipartiteGraph.rightVerts (symMatching K ℓ J)) := by
  have hstep : (2 * K + 1) * ℓ = 2 * K * ℓ + ℓ := by ring
  have hdiff : Int.natAbs ((rsSubvecSum J a : ℤ) - (rsSubvecSum J b : ℤ)) =
      (2 * K + 1) * (I ∩ J).card := by
    rcases Finset.mem_union.mp he with h1 | h2
    · have hm := mem_goelMatching_iff.mp h1
      dsimp only at hm
      rw [hm.2.2]
      exact subvecSum_diff_eq hm.2.1
    · have hm := mem_symMatching_iff.mp h2
      dsimp only at hm
      rw [natAbs_sub_comm, hm.2.2]
      exact subvecSum_diff_eq hm.2.1
  have hle : (2 * K + 1) * (I ∩ J).card ≤ ℓ := by
    have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
    have hbound : (((2 * K + 1) * (I ∩ J).card : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
      have hcoef : (2 * (K : ℝ) + 1) * (5 / (12 * (K : ℝ))) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by positivity)]
        linarith
      calc (((2 * K + 1) * (I ∩ J).card : ℕ) : ℝ)
          = (2 * (K : ℝ) + 1) * ((I ∩ J).card : ℝ) := by push_cast; ring
        _ ≤ (2 * (K : ℝ) + 1) * ((5 / (12 * (K : ℝ))) * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hinter (by positivity)
        _ = ((2 * (K : ℝ) + 1) * (5 / (12 * (K : ℝ)))) * (ℓ : ℝ) := by ring
        _ ≤ 1 * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
        _ = (ℓ : ℝ) := one_mul _
    exact_mod_cast hbound
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨y₁, hy₁⟩ := BipartiteGraph.mem_leftVerts_iff.mp ha
    obtain ⟨x₂, hx₂⟩ := BipartiteGraph.mem_rightVerts_iff.mp hb
    have hblueA : rsIsBlue (2 * K * ℓ) ℓ (rsSubvecSum J a) := (mem_goelMatching_iff.mp hy₁).1
    have hgoel₂ := mem_goelMatching_iff.mp hx₂
    dsimp only at hgoel₂
    have hredB : rsIsRed (2 * K * ℓ) ℓ (rsSubvecSum J b) := by
      rw [hgoel₂.2.2]
      exact rsIsRed_shiftVec hgoel₂.2.1 hJ hstep hgoel₂.1
    have hsep := rs_blue_red_sep hblueA hredB
    omega
  · rintro ⟨ha, hb⟩
    obtain ⟨y₁, hy₁⟩ := BipartiteGraph.mem_leftVerts_iff.mp ha
    obtain ⟨x₂, hx₂⟩ := BipartiteGraph.mem_rightVerts_iff.mp hb
    have hsym₁ := mem_symMatching_iff.mp hy₁
    dsimp only at hsym₁
    have hredA : rsIsRed (2 * K * ℓ) ℓ (rsSubvecSum J a) := by
      rw [hsym₁.2.2]
      exact rsIsRed_shiftVec hsym₁.2.1 hJ hstep hsym₁.1
    have hblueB : rsIsBlue (2 * K * ℓ) ℓ (rsSubvecSum J b) := (mem_symMatching_iff.mp hx₂).1
    have hsep := rs_blue_red_sep hblueB hredA
    rw [natAbs_sub_comm] at hsep
    omega

/-! ### 3. Size Lower Bound on `M_I` and `M_I'` -/

private theorem card_blue_residue_block {a b s' : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (Finset.univ.filter fun r : Fin (2 * a + 2 * b) => rsIsBlue a b (s' + r.val)).card = a := by
  let w := 2 * a + 2 * b
  have hw : 0 < w := by dsimp only [w]; omega
  let shift : Fin w ≃ Fin w :=
    { toFun := fun r => ⟨(s' + r.val) % w, Nat.mod_lt _ hw⟩
      invFun := fun t => ⟨(t.val + (w - s' % w)) % w, Nat.mod_lt _ hw⟩
      left_inv := fun r => by
        ext
        simp only
        have hr := r.isLt
        have hs := Nat.mod_lt s' hw
        have hdiv := Nat.div_add_mod s' w
        have hmod1 : ((s' + r.val) % w + (w - s' % w)) % w =
            (s' + r.val + (w - s' % w)) % w := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod1]
        have hEq : s' + r.val + (w - s' % w) = w * (s' / w + 1) + r.val := by
          have : w * (s' / w + 1) = w * (s' / w) + w := by ring
          omega
        rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      right_inv := fun t => by
        ext
        simp only
        have ht := t.isLt
        have hs := Nat.mod_lt s' hw
        have hdiv := Nat.div_add_mod s' w
        have hmod1 : (s' + (t.val + (w - s' % w)) % w) % w =
            (s' + (t.val + (w - s' % w))) % w := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod1]
        have hEq : s' + (t.val + (w - s' % w)) = w * (s' / w + 1) + t.val := by
          have : w * (s' / w + 1) = w * (s' / w) + w := by ring
          omega
        rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt ht] }
  have hcard : (Finset.univ.filter fun r : Fin w => rsIsBlue a b (s' + r.val)).card =
      (Finset.univ.filter fun t : Fin w => a + b ≤ t.val ∧ t.val < 2 * a + b).card := by
    refine Finset.card_bij (fun r _ => shift r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ hEq
      exact shift.injective hEq
    · intro t ht
      refine ⟨shift.symm t, ?_, shift.apply_symm_apply t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hval : (s' + (shift.symm t).val) % w = t.val :=
        congrArg Fin.val (shift.apply_symm_apply t)
      change a + b ≤ (s' + (shift.symm t).val) % w ∧ (s' + (shift.symm t).val) % w < 2 * a + b
      rw [hval]
      exact ht
  rw [hcard]
  have hbij : (Finset.univ.filter fun t : Fin w => a + b ≤ t.val ∧ t.val < 2 * a + b).card =
      (Finset.univ : Finset (Fin a)).card := by
    refine Finset.card_bij (fun t ht => ⟨t.val - (a + b), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ h₁ t₂ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hv : t₁.val - (a + b) = t₂.val - (a + b) := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨a + b + j.val, by dsimp only [w]; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; simp
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private theorem rs_card_poly_bound {K ℓ : ℕ} (hK : 1 ≤ K) (hℓ : 3 * K ≤ ℓ) :
    let m := 6 * K * ℓ
    let a := 2 * K * ℓ
    let w := 2 * a + 2 * ℓ
    let step := 2 * K + 1
    let q := m ^ 2 / w
    (K - 1) * m ^ 2 + 2 * K * (m * (step + 1)) ≤ 2 * K * (q * a) := by
  intro m a w step q
  have hℓpos : 0 < ℓ := by omega
  have hwpos : 0 < w := by dsimp only [w, a]; positivity
  have hqw : m ^ 2 ≤ q * w + w := by
    have hdiv := Nat.div_add_mod (m ^ 2) w
    have hmod := Nat.mod_lt (m ^ 2) hwpos
    change m ^ 2 ≤ m ^ 2 / w * w + w
    nlinarith
  suffices hmul : ((K - 1) * m ^ 2 + 2 * K * (m * (step + 1))) * w ≤ 2 * K * (q * a) * w by
    exact Nat.le_of_mul_le_mul_right hmul hwpos
  have hqwa : 2 * K * a * m ^ 2 ≤ 2 * K * (q * a) * w + 2 * K * a * w := by
    have h1 : 2 * K * a * m ^ 2 ≤ 2 * K * a * (q * w + w) := Nat.mul_le_mul_left _ hqw
    linarith
  have hKm : K * m ^ 2 * w = (4 * K ^ 2 + 2 * K) * 36 * K ^ 2 * ℓ ^ 3 := by
    dsimp only [m, a, w]; ring
  have hm2w : m ^ 2 * w = (4 * K + 2) * 36 * K ^ 2 * ℓ ^ 3 := by
    dsimp only [m, a, w]; ring
  have h2Kam2 : 2 * K * a * m ^ 2 = 4 * K ^ 2 * 36 * K ^ 2 * ℓ ^ 3 := by
    dsimp only [m, a]; ring
  have hK1 : (K - 1) * m ^ 2 * w + m ^ 2 * w = K * m ^ 2 * w := by
    calc (K - 1) * m ^ 2 * w + m ^ 2 * w
        = ((K - 1) + 1) * (m ^ 2 * w) := by ring
      _ = K * m ^ 2 * w := by rw [show K - 1 + 1 = K by omega]; ring
  have hLHS_eq : 2 * K * (m * (step + 1)) * w + 2 * K * a * w =
      K ^ 2 * ℓ ^ 2 * ((4 * K + 2) * (24 * K + 28)) := by
    dsimp only [m, a, w, step]; ring
  have hstep1 : (4 * K + 2) * (24 * K + 28) ≤ 72 * (K + 1) * (3 * K) := by nlinarith
  have hstep2 : K ^ 2 * ℓ ^ 2 * ((4 * K + 2) * (24 * K + 28)) ≤
      (2 * K + 2) * 36 * K ^ 2 * ℓ ^ 3 := by
    calc K ^ 2 * ℓ ^ 2 * ((4 * K + 2) * (24 * K + 28))
        ≤ K ^ 2 * ℓ ^ 2 * (72 * (K + 1) * (3 * K)) := Nat.mul_le_mul_left _ hstep1
      _ ≤ K ^ 2 * ℓ ^ 2 * (72 * (K + 1) * ℓ) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hℓ)
      _ = (2 * K + 2) * 36 * K ^ 2 * ℓ ^ 3 := by ring
  have hdiff_eq : (K - 1) * m ^ 2 * w + (2 * K + 2) * 36 * K ^ 2 * ℓ ^ 3 = 2 * K * a * m ^ 2 := by
    have hdiff_nat : (4 * K ^ 2 + 2 * K) * 36 * K ^ 2 * ℓ ^ 3 + (2 * K + 2) * 36 * K ^ 2 * ℓ ^ 3 =
        4 * K ^ 2 * 36 * K ^ 2 * ℓ ^ 3 + (4 * K + 2) * 36 * K ^ 2 * ℓ ^ 3 := by ring
    omega
  have hpoly : ((K - 1) * m ^ 2 + 2 * K * (m * (step + 1))) * w + 2 * K * a * w ≤
      2 * K * a * m ^ 2 := by
    have hdist : ((K - 1) * m ^ 2 + 2 * K * (m * (step + 1))) * w + 2 * K * a * w =
        (K - 1) * m ^ 2 * w + (2 * K * (m * (step + 1)) * w + 2 * K * a * w) := by ring
    omega
  omega

/-- Exact size lower bound on `goelMatching K ℓ I` for `K ≥ 1`, `ℓ ≥ 3 * K`, and `|I| = ℓ`:
`2 * K * |M_I| ≥ (K - 1) * N` (equivalently `|M_I| ≥ (1/2 - 1/(2K)) * N`). -/
theorem card_goelMatching_ge {K ℓ : ℕ} (hK : 1 ≤ K) (hℓ : 3 * K ≤ ℓ)
    {I : Finset (Fin (6 * K * ℓ))} (hI : I.card = ℓ) :
    (K - 1) * (6 * K * ℓ) ^ (2 * (6 * K * ℓ)) ≤ 2 * K * (goelMatching K ℓ I).card := by
  let m := 6 * K * ℓ
  let a := 2 * K * ℓ
  let w := 2 * a + 2 * ℓ
  let step := 2 * K + 1
  have hℓpos : 0 < ℓ := by omega
  have hmpos : 0 < m := by dsimp only [m]; positivity
  have hapos : 0 < a := by dsimp only [a]; positivity
  have hwpos : 0 < w := by dsimp only [w]; positivity
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hI_ne
  let blueSet := Finset.univ.filter fun x : RSVertex m => rsIsBlue a ℓ (rsSubvecSum I x)
  let badSet := Finset.univ.filter fun x : RSVertex m => ¬ rsAllCoordsGt step x
  let goodSet := Finset.univ.filter fun x : RSVertex m =>
    rsIsBlue a ℓ (rsSubvecSum I x) ∧ rsAllCoordsGt step x
  have hcard_goel : (goelMatching K ℓ I).card = goodSet.card := by
    unfold goelMatching
    refine Finset.card_image_of_injOn fun x _ y _ hEq => congrArg Prod.fst hEq
  have hgood_ge : blueSet.card ≤ goodSet.card + badSet.card := by
    have hsub : blueSet ⊆ goodSet ∪ badSet := by
      intro x hx
      simp only [blueSet, goodSet, badSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      by_cases hgt : rsAllCoordsGt step x
      · exact Or.inl ⟨hx, hgt⟩
      · exact Or.inr hgt
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  let q := m ^ 2 / w
  have hblue_ge : q * a * (m ^ 2) ^ (m - 1) ≤ blueSet.card := by
    let split : RSVertex m ≃ Fin (m ^ 2) × ({i : Fin m // i ≠ i₀} → Fin (m ^ 2)) :=
      { toFun := fun x => (x i₀, fun i => x i.1)
        invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
        left_inv := fun x => by ext i; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun ⟨v, rest⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
    have hcard_rest : Fintype.card ({i : Fin m // i ≠ i₀} → Fin (m ^ 2)) = (m ^ 2) ^ (m - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
      congr 1
    have hblue_eq : blueSet.card =
        ∑ rest : {i : Fin m // i ≠ i₀} → Fin (m ^ 2),
          (Finset.univ.filter fun v : Fin (m ^ 2) =>
            rsIsBlue a ℓ (rsSubvecSum I (split.symm (v, rest)))).card := by
      have h1 : blueSet.card =
          (Finset.univ.filter fun p : Fin (m ^ 2) × ({i : Fin m // i ≠ i₀} → Fin (m ^ 2)) =>
            rsIsBlue a ℓ (rsSubvecSum I (split.symm p))).card := by
        refine Finset.card_bij (fun x _ => split x) ?_ ?_ ?_
        · intro x hx
          simp only [blueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          simpa using hx
        · intro x₁ _ x₂ _ hEq; exact split.injective hEq
        · intro p hp
          refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
          simp only [blueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun rest _ => by rw [Finset.card_filter]
    have hconst : ∑ _rest : {i : Fin m // i ≠ i₀} → Fin (m ^ 2), q * a =
        Fintype.card ({i : Fin m // i ≠ i₀} → Fin (m ^ 2)) * (q * a) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hblue_eq, ← hcard_rest, Nat.mul_comm (q * a), ← hconst]
    refine Finset.sum_le_sum fun rest _ => ?_
    let s' := ∑ i ∈ I.erase i₀, (split.symm (⟨0, by positivity⟩, rest) i).val
    have hsum_eq : ∀ v : Fin (m ^ 2),
        rsSubvecSum I (split.symm (v, rest)) = s' + v.val := by
      intro v
      unfold rsSubvecSum
      rw [← Finset.add_sum_erase _ _ hi₀, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [split, hne]
      · simp [split]
    simp_rw [hsum_eq]
    have hblock : ∀ j : Fin q,
        (Finset.univ.filter fun r : Fin w => rsIsBlue a ℓ (s' + (j.val * w + r.val))).card = a := by
      intro j
      have hmod : ∀ r : Fin w,
          rsIsBlue a ℓ (s' + (j.val * w + r.val)) ↔ rsIsBlue a ℓ (s' + r.val) := by
        intro r
        have hEq : s' + (j.val * w + r.val) = (s' + r.val) + (2 * a + 2 * ℓ) * j.val := by
          dsimp only [w]; ring
        simp only [rsIsBlue, hEq, Nat.add_mul_mod_self_left]
      simp_rw [hmod]
      exact card_blue_residue_block hapos hℓpos
    let emb : Fin q × Fin w ↪ Fin (m ^ 2) :=
      { toFun := fun p => ⟨p.1.val * w + p.2.val, by
          have h1 : (p.1.val + 1) * w ≤ q * w := Nat.mul_le_mul_right w p.1.isLt
          have h2 : q * w ≤ m ^ 2 := Nat.div_mul_le_self (m ^ 2) w
          have h3 := p.2.isLt
          nlinarith⟩
        inj' := fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ hEq => by
          have hv : j₁.val * w + r₁.val = j₂.val * w + r₂.val := congrArg Fin.val hEq
          have hr1 := r₁.isLt
          have hr2 := r₂.isLt
          have hj : j₁.val = j₂.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (j₁.val + 1) * w ≤ j₂.val * w := Nat.mul_le_mul_right w hlt
              nlinarith
            · have : (j₂.val + 1) * w ≤ j₁.val * w := Nat.mul_le_mul_right w hgt
              nlinarith
          have hr : r₁.val = r₂.val := by nlinarith
          exact Prod.ext (Fin.ext hj) (Fin.ext hr) }
    let sub := Finset.univ.filter fun p : Fin q × Fin w =>
      rsIsBlue a ℓ (s' + (p.1.val * w + p.2.val))
    have hsub_card : sub.card = q * a := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [← Finset.card_filter, hblock]
      simp
    rw [← hsub_card, ← Finset.card_map emb]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_map.mp hv with ⟨p, hp, rfl⟩
    simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  have hstep_le : step + 1 ≤ m ^ 2 := by
    dsimp only [m, step]
    have : 6 * K * ℓ ≥ 18 * K := by nlinarith
    nlinarith
  have hbad_le : badSet.card ≤ m * (step + 1) * (m ^ 2) ^ (m - 1) := by
    have hsub : badSet ⊆ Finset.univ.biUnion fun i : Fin m =>
        Finset.univ.filter fun x : RSVertex m => (x i).val ≤ step := by
      intro x hx
      simp only [badSet, rsAllCoordsGt, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_lt] at hx
      obtain ⟨i, hi⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi⟩⟩
    have hcoord_card : ∀ i : Fin m,
        (Finset.univ.filter fun x : RSVertex m => (x i).val ≤ step).card =
          (step + 1) * (m ^ 2) ^ (m - 1) := by
      intro i
      let split : RSVertex m ≃ Fin (m ^ 2) × ({j : Fin m // j ≠ i} → Fin (m ^ 2)) :=
        { toFun := fun x => (x i, fun j => x j.1)
          invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
          left_inv := fun x => by ext j; by_cases h : j = i <;> simp [h]
          right_inv := fun ⟨v, rest⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
      have hbij : (Finset.univ.filter fun x : RSVertex m => (x i).val ≤ step).card =
          (Finset.univ.filter fun v : Fin (m ^ 2) => v.val ≤ step).card *
            Fintype.card ({j : Fin m // j ≠ i} → Fin (m ^ 2)) := by
        rw [← Finset.card_univ, ← Finset.card_product]
        refine Finset.card_bij (fun x _ => split x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, split,
            Equiv.coe_fn_mk, and_true] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ hEq; exact split.injective hEq
        · intro p hp
          refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
            and_true] at hp ⊢
          simpa [split] using hp
      have hrest_i : Fintype.card ({j : Fin m // j ≠ i} → Fin (m ^ 2)) = (m ^ 2) ^ (m - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
        congr 1
      rw [hbij, hrest_i]
      congr 1
      have hsmall : (Finset.univ.filter fun v : Fin (m ^ 2) => v.val ≤ step).card =
          (Finset.univ : Finset (Fin (step + 1))).card := by
        refine Finset.card_bij (fun v hv => ⟨v.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro v₁ _ v₂ _ hEq; exact Fin.ext (by simpa [Fin.ext_iff] using hEq)
        · intro j _
          refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hstep_le⟩, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.lt_succ_iff.mp j.isLt
      rw [hsmall, Finset.card_univ, Fintype.card_fin]
    calc badSet.card
        ≤ ∑ i : Fin m, (Finset.univ.filter fun x : RSVertex m => (x i).val ≤ step).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _i : Fin m, (step + 1) * (m ^ 2) ^ (m - 1) :=
          Finset.sum_congr rfl fun i _ => hcoord_card i
      _ = m * (step + 1) * (m ^ 2) ^ (m - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          dsimp only [m]; ring
  have hpow : m ^ (2 * m) = m ^ 2 * (m ^ 2) ^ (m - 1) := by
    rw [pow_mul, ← pow_succ', Nat.sub_add_cancel hmpos]
  change (K - 1) * m ^ (2 * m) ≤ 2 * K * (goelMatching K ℓ I).card
  rw [hcard_goel, hpow]
  have hcoeff : (K - 1) * m ^ 2 + 2 * K * (m * (step + 1)) ≤ 2 * K * (q * a) :=
    rs_card_poly_bound hK hℓ
  have h1 : (K - 1) * (m ^ 2 * (m ^ 2) ^ (m - 1)) +
      2 * K * (m * (step + 1) * (m ^ 2) ^ (m - 1)) ≤
      2 * K * (q * a * (m ^ 2) ^ (m - 1)) := by
    have hmul := Nat.mul_le_mul_right ((m ^ 2) ^ (m - 1)) hcoeff
    linarith
  have h2 : 2 * K * (q * a * (m ^ 2) ^ (m - 1)) ≤ 2 * K * blueSet.card :=
    Nat.mul_le_mul_left _ hblue_ge
  have h3 : 2 * K * blueSet.card ≤ 2 * K * goodSet.card + 2 * K * badSet.card := by nlinarith
  have h4 : 2 * K * badSet.card ≤ 2 * K * (m * (step + 1) * (m ^ 2) ^ (m - 1)) :=
    Nat.mul_le_mul_left _ hbad_le
  omega

/-! ### 4. Theorem `thm:RSgraphdense+perfect`: RS Graphs with Near-Perfect Matchings -/

/-- Exact construction of a dense `(r, 2 t)`-Ruzsa-Szemerédi graph on `N = (6 K ℓ)^(12 K ℓ)`
vertices per side whose `2 t` induced matchings pair up into `t` disjoint near-perfect
matchings of exact size `2 * r`, for any `K ≥ 10` (`δ = 1 / K`) and sufficiently large `ℓ`. -/
theorem exists_rs_graph_exact_unit_frac {K : ℕ} (hK : 10 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℕ, (120 * K) ^ 2 ≤ ℓ →
      let m := 6 * K * ℓ
      let N := m ^ (2 * m)
      let r := N / 2 - N / K
      ∃ (G : BipartiteGraph (RSVertex m) (RSVertex m))
        (t : ℕ) (M M' : Fin t → Finset (RSVertex m × RSVertex m)),
        N = Fintype.card (RSVertex m) ∧
        (r : ℝ) = (1 / 2 - 1 / (K : ℝ)) * (N : ℝ) ∧
        (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) ≤ (t : ℝ) ∧
        (∀ i, (M i).card = r ∧ (M' i).card = r) ∧
        (∀ i, Disjoint (BipartiteGraph.leftVerts (M i)) (BipartiteGraph.leftVerts (M' i)) ∧
              Disjoint (BipartiteGraph.rightVerts (M i)) (BipartiteGraph.rightVerts (M' i))) ∧
        (∀ i, G.IsMatching (M i ∪ M' i) ∧ (M i ∪ M' i).card = 2 * r) ∧
        (∀ i j, i ≠ j → Disjoint (M i ∪ M' i) (M j ∪ M' j)) ∧
        (∀ e, e ∈ G.edges ↔ ∃ i, e ∈ M i ∪ M' i) ∧
        (∀ i, G.IsInducedMatching (M i) ∧ G.IsInducedMatching (M' i)) ∧
        G.IsRuzsaSzemerediGraph r (2 * t) := by
  classical
  refine ⟨1 / (720 * (K : ℝ) ^ 2), by positivity, fun ℓ hℓ => ?_⟩
  let m := 6 * K * ℓ
  let N := m ^ (2 * m)
  let r := N / 2 - N / K
  have hℓ_ge3K : 3 * K ≤ ℓ := by nlinarith
  have hℓ_pos : 1 ≤ ℓ := by nlinarith
  have hm_ge18 : 18 ≤ m := by dsimp only [m]; nlinarith
  have hdvd2 : 2 ∣ N := by
    have h2m : 2 ∣ m := ⟨3 * K * ℓ, by dsimp only [m]; ring⟩
    exact dvd_pow h2m (by omega : 2 * m ≠ 0)
  have hdvdK : K ∣ N := by
    have hKm : K ∣ m := ⟨6 * ℓ, by dsimp only [m]; ring⟩
    exact dvd_pow hKm (by omega : 2 * m ≠ 0)
  have hr_eq : (r : ℝ) = (1 / 2 - 1 / (K : ℝ)) * (N : ℝ) := by
    obtain ⟨q2, hq2⟩ := hdvd2
    obtain ⟨qK, hqK⟩ := hdvdK
    have hle : N / K ≤ N / 2 := Nat.div_le_div_left (by omega) (by omega)
    have h1 : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
      have : N / 2 = q2 := by rw [hq2, Nat.mul_div_cancel_left _ (by omega)]
      rw [this, hq2]; push_cast; ring
    have h2 : ((N / K : ℕ) : ℝ) = (N : ℝ) / (K : ℝ) := by
      have : N / K = qK := by rw [hqK, Nat.mul_div_cancel_left _ (by omega)]
      rw [this, hqK]; push_cast
      have hKpos : (K : ℝ) ≠ 0 := by positivity
      field_simp [hKpos]
    dsimp only [r]
    rw [Nat.cast_sub hle, h1, h2]
    ring
  obtain ⟨𝒯, h𝒯card, h𝒯inter, h𝒯size⟩ := exists_small_intersection_family hK hℓ_pos
  have hge_r : ∀ I ∈ 𝒯, r ≤ (goelMatching K ℓ I).card := by
    intro I hI
    have hbound := card_goelMatching_ge (by omega : 1 ≤ K) hℓ_ge3K (h𝒯card I hI)
    have hNle : 2 * K * r ≤ (K - 1) * N := by
      obtain ⟨q2, hq2⟩ := hdvd2
      obtain ⟨qK, hqK⟩ := hdvdK
      have h1 : N / 2 = q2 := by rw [hq2, Nat.mul_div_cancel_left _ (by omega)]
      have h2 : N / K = qK := by rw [hqK, Nat.mul_div_cancel_left _ (by omega)]
      have hle : qK ≤ q2 := by nlinarith
      have hr2 : r = q2 - qK := by dsimp only [r]; rw [h1, h2]
      have hK1 : (K - 1) * N + N = K * N := by
        calc (K - 1) * N + N = ((K - 1) + 1) * N := by ring
          _ = K * N := by rw [show K - 1 + 1 = K by omega]
      have h1' : 2 * K * q2 = K * N := by nlinarith
      have h2' : 2 * K * qK = 2 * N := by nlinarith
      have h2Kr : 2 * K * r = K * N - 2 * N := by
        rw [hr2, Nat.mul_sub, h1', h2']
      omega
    have : 2 * K * r ≤ 2 * K * (goelMatching K ℓ I).card := hNle.trans hbound
    exact Nat.le_of_mul_le_mul_left this (by omega)
  let e𝒯 : Fin 𝒯.card ≃ 𝒯 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒯)).symm
  have hsub_ex : ∀ i : Fin 𝒯.card,
      ∃ S ⊆ goelMatching K ℓ (e𝒯 i).1, S.card = r :=
    fun i => Finset.exists_subset_card_eq (hge_r (e𝒯 i).1 (e𝒯 i).2)
  choose M hMsub hMcard using hsub_ex
  let M' : Fin 𝒯.card → Finset (RSVertex m × RSVertex m) :=
    fun i => (M i).map ⟨Prod.swap, Prod.swap_injective⟩
  have hM'sub : ∀ i, M' i ⊆ symMatching K ℓ (e𝒯 i).1 := fun i => by
    intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    exact Finset.mem_map.mpr ⟨e', hMsub i he', rfl⟩
  have hM'card : ∀ i, (M' i).card = r := fun i => by
    rw [Finset.card_map, hMcard i]
  let G : BipartiteGraph (RSVertex m) (RSVertex m) :=
    ⟨Finset.univ.biUnion fun i : Fin 𝒯.card => M i ∪ M' i⟩
  have hvdisj : ∀ i,
      Disjoint (BipartiteGraph.leftVerts (M i)) (BipartiteGraph.leftVerts (M' i)) ∧
      Disjoint (BipartiteGraph.rightVerts (M i)) (BipartiteGraph.rightVerts (M' i)) := by
    intro i
    have hvd :=
      goelMatching_symMatching_vertex_disjoint (K := K) (ℓ := ℓ) (h𝒯card (e𝒯 i).1 (e𝒯 i).2)
    exact ⟨hvd.1.mono (Finset.image_subset_image (hMsub i)) (Finset.image_subset_image (hM'sub i)),
      hvd.2.mono (Finset.image_subset_image (hMsub i)) (Finset.image_subset_image (hM'sub i))⟩
  have hed_disj_self : ∀ i, Disjoint (M i) (M' i) := by
    intro i
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact Finset.disjoint_left.mp (hvdisj i).1
      (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, h1⟩)
      (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, h2⟩)
  have hcross : ∀ i j, i ≠ j → ∀ e ∈ M i ∪ M' i,
      ¬ (e.1 ∈ BipartiteGraph.leftVerts (M j) ∧ e.2 ∈ BipartiteGraph.rightVerts (M j)) ∧
      ¬ (e.1 ∈ BipartiteGraph.leftVerts (M' j) ∧ e.2 ∈ BipartiteGraph.rightVerts (M' j)) := by
    intro i j hne e he
    have hIneq : (e𝒯 i).1 ≠ (e𝒯 j).1 := fun h => hne (e𝒯.injective (Subtype.ext h))
    have hinter := h𝒯inter (e𝒯 i).1 (e𝒯 i).2 (e𝒯 j).1 (e𝒯 j).2 hIneq
    have heFull : e ∈ goelMatching K ℓ (e𝒯 i).1 ∪ symMatching K ℓ (e𝒯 i).1 := by
      rcases Finset.mem_union.mp he with h1 | h2
      · exact Finset.mem_union_left _ (hMsub i h1)
      · exact Finset.mem_union_right _ (hM'sub i h2)
    have hcr := rs_cross_no_induced (by omega : 3 ≤ K) (h𝒯card (e𝒯 j).1 (e𝒯 j).2) hinter heFull
    exact ⟨fun ⟨ha, hb⟩ => hcr.1 ⟨Finset.image_subset_image (hMsub j) ha,
        Finset.image_subset_image (hMsub j) hb⟩,
      fun ⟨ha, hb⟩ => hcr.2 ⟨Finset.image_subset_image (hM'sub j) ha,
        Finset.image_subset_image (hM'sub j) hb⟩⟩
  have hpair_disj : ∀ i j, i ≠ j → Disjoint (M i ∪ M' i) (M j ∪ M' j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_union.mp h2 with hj1 | hj2
    · exact (hcross i j hne e h1).1
        ⟨BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, hj1⟩,
          BipartiteGraph.mem_rightVerts_iff.mpr ⟨e.1, hj1⟩⟩
    · exact (hcross i j hne e h1).2
        ⟨BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, hj2⟩,
          BipartiteGraph.mem_rightVerts_iff.mpr ⟨e.1, hj2⟩⟩
  have hM_match : ∀ i, G.IsMatching (M i) := fun i => by
    have hsubG : M i ⊆ G.edges := fun e he =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ he⟩
    let Gfull : BipartiteGraph (RSVertex m) (RSVertex m) := ⟨goelMatching K ℓ (e𝒯 i).1⟩
    have hm :=
      BipartiteGraph.isMatching_iff.mp (goelMatching_isMatching (G := Gfull) Finset.Subset.rfl)
    exact BipartiteGraph.isMatching_iff.mpr
      ⟨hsubG, fun e₁ h₁ e₂ h₂ => hm.2.1 e₁ (hMsub i h₁) e₂ (hMsub i h₂),
        fun e₁ h₁ e₂ h₂ => hm.2.2 e₁ (hMsub i h₁) e₂ (hMsub i h₂)⟩
  have hM'_match : ∀ i, G.IsMatching (M' i) := fun i => by
    have hsubG : M' i ⊆ G.edges := fun e he =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ he⟩
    let Gfull : BipartiteGraph (RSVertex m) (RSVertex m) := ⟨symMatching K ℓ (e𝒯 i).1⟩
    have hm :=
      BipartiteGraph.isMatching_iff.mp (symMatching_isMatching (G := Gfull) Finset.Subset.rfl)
    exact BipartiteGraph.isMatching_iff.mpr
      ⟨hsubG, fun e₁ h₁ e₂ h₂ => hm.2.1 e₁ (hM'sub i h₁) e₂ (hM'sub i h₂),
        fun e₁ h₁ e₂ h₂ => hm.2.2 e₁ (hM'sub i h₁) e₂ (hM'sub i h₂)⟩
  have hunion_match : ∀ i, G.IsMatching (M i ∪ M' i) ∧ (M i ∪ M' i).card = 2 * r := by
    intro i
    have hm1 := BipartiteGraph.isMatching_iff.mp (hM_match i)
    have hm2 := BipartiteGraph.isMatching_iff.mp (hM'_match i)
    refine ⟨BipartiteGraph.isMatching_iff.mpr ⟨Finset.union_subset hm1.1 hm2.1, ?_, ?_⟩, ?_⟩
    · intro e₁ h₁ e₂ h₂ ha
      rcases Finset.mem_union.mp h₁ with h1 | h1 <;> rcases Finset.mem_union.mp h₂ with h2 | h2
      · exact hm1.2.1 e₁ h1 e₂ h2 ha
      · exfalso
        exact Finset.disjoint_left.mp (hvdisj i).1
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₁.2, h1⟩)
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₂.2, ha ▸ h2⟩)
      · exfalso
        exact Finset.disjoint_left.mp (hvdisj i).1
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₂.2, ha.symm ▸ h2⟩)
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₁.2, h1⟩)
      · exact hm2.2.1 e₁ h1 e₂ h2 ha
    · intro e₁ h₁ e₂ h₂ hb
      rcases Finset.mem_union.mp h₁ with h1 | h1 <;> rcases Finset.mem_union.mp h₂ with h2 | h2
      · exact hm1.2.2 e₁ h1 e₂ h2 hb
      · exfalso
        exact Finset.disjoint_left.mp (hvdisj i).2
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₁.1, h1⟩)
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₂.1, hb ▸ h2⟩)
      · exfalso
        exact Finset.disjoint_left.mp (hvdisj i).2
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₂.1, hb.symm ▸ h2⟩)
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₁.1, h1⟩)
      · exact hm2.2.2 e₁ h1 e₂ h2 hb
    · rw [Finset.card_union_of_disjoint (hed_disj_self i), hMcard i, hM'card i, two_mul]
  have hind : ∀ i, G.IsInducedMatching (M i) ∧ G.IsInducedMatching (M' i) := by
    intro i
    constructor
    · rw [BipartiteGraph.isInducedMatching_iff_bipartite]
      refine ⟨hM_match i, fun a b hab ha hb => ?_⟩
      rcases Finset.mem_biUnion.mp hab with ⟨j, _, hj⟩
      by_cases hEq : j = i
      · subst hEq
        rcases Finset.mem_union.mp hj with h1 | h2
        · exact h1
        · exfalso
          exact Finset.disjoint_left.mp (hvdisj j).1 ha
            (BipartiteGraph.mem_leftVerts_iff.mpr ⟨b, h2⟩)
      · exact False.elim ((hcross j i hEq (a, b) hj).1 ⟨ha, hb⟩)
    · rw [BipartiteGraph.isInducedMatching_iff_bipartite]
      refine ⟨hM'_match i, fun a b hab ha hb => ?_⟩
      rcases Finset.mem_biUnion.mp hab with ⟨j, _, hj⟩
      by_cases hEq : j = i
      · subst hEq
        rcases Finset.mem_union.mp hj with h1 | h2
        · exfalso
          exact Finset.disjoint_left.mp (hvdisj j).1
            (BipartiteGraph.mem_leftVerts_iff.mpr ⟨b, h1⟩) ha
        · exact h2
      · exact False.elim ((hcross j i hEq (a, b) hj).2 ⟨ha, hb⟩)
  have ht_bound : (N : ℝ) ^ ((1 / (720 * (K : ℝ) ^ 2)) / Real.log (Real.log (N : ℝ))) ≤
      (𝒯.card : ℝ) := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have hN_pos : (0 : ℝ) < N := by positivity
    have hlogN : Real.log (N : ℝ) = 2 * (m : ℝ) * Real.log (m : ℝ) := by
      simp only [N]
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
      rw [Real.le_log_iff_exp_le hm_pos]
      have h3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
      exact (lt_trans Real.exp_one_lt_d9 (by norm_num)).le.trans h3
    have hlogN_ge_m : (m : ℝ) ≤ Real.log (N : ℝ) := by
      rw [hlogN]; nlinarith
    have hloglogN_ge : Real.log (m : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log hm_pos hlogN_ge_m
    have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (by norm_num)
      (hlogm_ge1.trans hloglogN_ge)
    have hexp_bound : ((1 / (720 * (K : ℝ) ^ 2)) / Real.log (Real.log (N : ℝ))) *
          Real.log (N : ℝ) ≤ (ℓ : ℝ) / (60 * (K : ℝ)) := by
      have hdiv : Real.log (m : ℝ) / Real.log (Real.log (N : ℝ)) ≤ 1 :=
        (div_le_one hloglogN_pos).mpr hloglogN_ge
      have hm_eq : (m : ℝ) = 6 * (K : ℝ) * (ℓ : ℝ) := by simp only [m]; push_cast; ring
      calc ((1 / (720 * (K : ℝ) ^ 2)) / Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ)
          = ((1 / (720 * (K : ℝ) ^ 2)) / Real.log (Real.log (N : ℝ))) *
              (2 * (m : ℝ) * Real.log (m : ℝ)) := congrArg _ hlogN
        _ = (2 * (m : ℝ) / (720 * (K : ℝ) ^ 2)) *
              (Real.log (m : ℝ) / Real.log (Real.log (N : ℝ))) := by ring
        _ ≤ (2 * (m : ℝ) / (720 * (K : ℝ) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (ℓ : ℝ) / (60 * (K : ℝ)) := by
            rw [mul_one, hm_eq]
            field_simp [(show (K : ℝ) ≠ 0 by positivity)]
            ring
    have hlogℓ_le : Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) / (60 * (K : ℝ)) := by
      have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h1 : Real.log (ℓ : ℝ) = 2 * Real.log (Real.sqrt (ℓ : ℝ)) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have h2 : Real.log (Real.sqrt (ℓ : ℝ)) ≤ Real.sqrt (ℓ : ℝ) :=
        (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
      have h3 : 120 * (K : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact_mod_cast hℓ
      have h4 : 2 * Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) / (60 * (K : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        nlinarith
      linarith
    have hpow_le_exp : (N : ℝ) ^ ((1 / (720 * (K : ℝ) ^ 2)) / Real.log (Real.log (N : ℝ))) ≤
        Real.exp ((ℓ : ℝ) / (30 * (K : ℝ))) / (ℓ : ℝ) := by
      rw [Real.rpow_def_of_pos hN_pos, le_div_iff₀ (by positivity)]
      have hℓ_exp : (ℓ : ℝ) = Real.exp (Real.log (ℓ : ℝ)) :=
        (Real.exp_log (by positivity)).symm
      conv_lhs => rw [hℓ_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsum : (ℓ : ℝ) / (60 * (K : ℝ)) + (ℓ : ℝ) / (60 * (K : ℝ)) =
          (ℓ : ℝ) / (30 * (K : ℝ)) := by ring
      rw [mul_comm]
      linarith
    exact hpow_le_exp.trans h𝒯size
  have hRS : G.IsRuzsaSzemerediGraph r (2 * 𝒯.card) := by
    rw [BipartiteGraph.isRuzsaSzemerediGraph_iff]
    let allM : Fin (2 * 𝒯.card) → Finset (RSVertex m × RSVertex m) := fun idx =>
      if h : idx.val < 𝒯.card then M ⟨idx.val, h⟩
      else M' ⟨idx.val - 𝒯.card, by omega⟩
    refine ⟨allM, ?_, ?_, ?_, ?_⟩
    · intro i j hne
      simp only [allM]
      split_ifs with hi hj hj
      · have hne' : (⟨i.val, hi⟩ : Fin 𝒯.card) ≠ ⟨j.val, hj⟩ :=
          fun h => hne (Fin.ext (by simpa [Fin.ext_iff] using h))
        exact (hpair_disj _ _ hne').mono Finset.subset_union_left Finset.subset_union_left
      · by_cases hEq : (⟨i.val, hi⟩ : Fin 𝒯.card) = ⟨j.val - 𝒯.card, by omega⟩
        · rw [hEq]; exact hed_disj_self _
        · exact (hpair_disj _ _ hEq).mono Finset.subset_union_left Finset.subset_union_right
      · by_cases hEq : (⟨i.val - 𝒯.card, by omega⟩ : Fin 𝒯.card) = ⟨j.val, hj⟩
        · rw [hEq]; exact (hed_disj_self _).symm
        · exact (hpair_disj _ _ hEq).mono Finset.subset_union_right Finset.subset_union_left
      · have hne' : (⟨i.val - 𝒯.card, by omega⟩ : Fin 𝒯.card) ≠ ⟨j.val - 𝒯.card, by omega⟩ := by
          intro h
          have hv : i.val - 𝒯.card = j.val - 𝒯.card := by simpa [Fin.ext_iff] using h
          exact hne (Fin.ext (by omega))
        exact (hpair_disj _ _ hne').mono Finset.subset_union_right Finset.subset_union_right
    · intro e
      simp only [G, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hi | hi⟩
        · refine ⟨⟨i.val, by omega⟩, ?_⟩
          simp [allM, i.isLt, hi]
        · refine ⟨⟨i.val + 𝒯.card, by omega⟩, ?_⟩
          have hnot : ¬ (i.val + 𝒯.card < 𝒯.card) := by omega
          simp [allM, hnot, hi]
      · rintro ⟨idx, hidx⟩
        simp only [allM] at hidx
        split_ifs at hidx with h
        · exact ⟨⟨idx.val, h⟩, Or.inl hidx⟩
        · exact ⟨⟨idx.val - 𝒯.card, by omega⟩, Or.inr hidx⟩
    · intro idx
      simp only [allM]
      split_ifs with h
      · exact (hMcard _).ge
      · exact (hM'card _).ge
    · intro idx
      simp only [allM]
      split_ifs with h
      · exact (hind _).1
      · exact (hind _).2
  refine ⟨G, 𝒯.card, M, M', (card_rsVertex m).symm, hr_eq, ht_bound,
    fun i => ⟨hMcard i, hM'card i⟩, hvdisj, hunion_match, hpair_disj, ?_, hind, hRS⟩
  intro e
  simp [G]

/-- **Theorem (`thm:RSgraphdense+perfect`, main.tex:370–372)**: For any small enough constant
`δ > 0` (here `0 < δ ≤ 1 / 10`), there exists a constant `c > 0` and an infinite family of
bipartite `(r, t)`-Ruzsa-Szemerédi graphs with `|A| = |B| = N`, `r ≥ (1/2 - δ) N`, and
`t ≥ N ^ (c / log (log N))`, containing at least `N ^ (c / log (log N))` pairwise disjoint
near-perfect matchings each of size at least `(1 - 2 δ) N` (and of exact size `(1 - 2 δ) N`
whenever `δ` is a unit fraction `1 / K`, via `exists_rs_graph_exact_unit_frac`). -/
theorem exists_ruzsaSzemeredi_near_perfect_matchings {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 10) :
    ∃ c : ℝ, 0 < c ∧ ∀ N₀ : ℕ, ∃ (N m r t : ℕ)
      (G : BipartiteGraph (RSVertex m) (RSVertex m))
      (P : Fin t → Finset (RSVertex m × RSVertex m)),
      N₀ ≤ N ∧
      N = Fintype.card (RSVertex m) ∧
      (1 / 2 - δ) * (N : ℝ) ≤ (r : ℝ) ∧
      (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) ≤ (t : ℝ) ∧
      G.IsRuzsaSzemerediGraph r (2 * t) ∧
      (∀ i, G.IsMatching (P i) ∧ (1 - 2 * δ) * (N : ℝ) ≤ ((P i).card : ℝ)) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
  let K : ℕ := max 10 (Nat.ceil (1 / δ))
  have hK10 : 10 ≤ K := le_max_left _ _
  have hinv_le : 1 / (K : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ (K : ℝ) := (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast le_max_right 10 _)
    have hKpos : (0 : ℝ) < K := by positivity
    rw [div_le_iff₀ hKpos]
    have := (div_le_iff₀ hδ0).mp h1
    linarith
  obtain ⟨c, hc, hfamily⟩ := exists_rs_graph_exact_unit_frac hK10
  refine ⟨c, hc, fun N₀ => ?_⟩
  let ℓ : ℕ := max ((120 * K) ^ 2) (N₀ + 1)
  have hℓ : (120 * K) ^ 2 ≤ ℓ := le_max_left _ _
  let m := 6 * K * ℓ
  let N := m ^ (2 * m)
  let r := N / 2 - N / K
  obtain ⟨G, t, M, M', hNcard, hr_eq, ht_ge, _, _, hunion, hdisj, _, _, hRS⟩ := hfamily ℓ hℓ
  have hN_ge : N₀ ≤ N := by
    have h1 : N₀ + 1 ≤ ℓ := le_max_right _ _
    have h2 : ℓ ≤ m := by dsimp only [m]; nlinarith
    have h3 : m ≤ m ^ (2 * m) := Nat.le_self_pow (by omega : 2 * m ≠ 0) m
    exact le_trans (by omega) h3
  refine ⟨N, m, r, t, G, fun i => M i ∪ M' i, hN_ge, hNcard, ?_, ht_ge, hRS, ?_, hdisj⟩
  · rw [hr_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · intro i
    refine ⟨(hunion i).1, ?_⟩
    rw [(hunion i).2, Nat.cast_mul, Nat.cast_ofNat, hr_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]

end Papers.arxiv_2107_07841
