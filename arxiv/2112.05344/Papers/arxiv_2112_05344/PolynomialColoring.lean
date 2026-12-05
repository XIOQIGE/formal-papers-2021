module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tzalik Maimon, "Sleeping Model: Local and
   Dynamic Algorithms", arXiv:2112.05344, https://arxiv.org/abs/2112.05344. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Papers.arxiv_2112_05344.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Unified Polynomial Coloring: Linial `O(Δ²)`-Coloring and Barenboim–Elkin Defective Coloring

Formalizes deterministic `O(log* C)`-round broadcast `LOCAL` (and hence sleeping-model) protocols
for both:

1. **Barenboim–Elkin defective coloring** (`arXiv:2112.05344`, Section 3.3, Algorithm 1 line 2,
   after [BEbook13]): for any `p ≥ 1`, computes a `(Δ / p)`-defective `576 * p²`-coloring in at
   most `2 * Nat.logStar C + 4` rounds from any proper `C`-coloring (such as unique IDs `< C`).
2. **Linial's `O(Δ²)`-proper-coloring** (`arXiv:2112.05344`, Sections 3.1, 3.2, 4, 5, after
   [L86]): obtained directly as the specialization `p = Δ + 1` (since `Δ / (Δ + 1) = 0`), yielding
   a proper `576 * (Δ + 1)²`-coloring in at most `2 * Nat.logStar C + 4` rounds.

## Main definitions

* `Papers.arxiv_2112_05344.IsDefectiveColoring`: vertex coloring with at most `d` monochromatic
  neighbors per vertex and colors `< q`.
* `Papers.arxiv_2112_05344.defectiveColoringRounds`: round budget `2 * Nat.logStar C + 4`.
* `Papers.arxiv_2112_05344.defectiveColoringProtocol`: iterated `O(log* C)`-round defective
  coloring sleeping protocol.
* `Papers.arxiv_2112_05344.linialColoringProtocol`: specialization to proper
  `576 * (Δ + 1)²`-coloring in `O(log* C)` rounds.

## Main results

* `Papers.arxiv_2112_05344.defectiveColoring_spec`: produces a `(Δ / p)`-defective
  `576 * p²`-coloring in `≤ 2 * Nat.logStar C + 4` clock (and awake) rounds.
* `Papers.arxiv_2112_05344.linialColoring_spec`: produces a proper `576 * (Δ + 1)²`-coloring in
  `≤ 2 * Nat.logStar C + 4` clock (and awake) rounds.
-/

public section

namespace Papers.arxiv_2112_05344

/-! ### Defective Coloring Predicate -/

/-- A vertex coloring `f : V → ℕ` of `G` is a `d`-defective `q`-coloring if every color is `< q`
and every vertex has at most `d` neighbors sharing its color. -/
def IsDefectiveColoring {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (d q : ℕ) (f : V → ℕ) : Prop :=
  (∀ u, f u < q) ∧ ∀ u, ((G.neighborFinset u).filter fun w ↦ f w = f u).card ≤ d

/-- Color range bound for a `d`-defective `q`-coloring. -/
theorem IsDefectiveColoring.lt {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d q : ℕ} {f : V → ℕ} (h : IsDefectiveColoring G d q f) (u : V) : f u < q :=
  h.1 u

/-- Monochromatic-neighbor degree bound for a `d`-defective `q`-coloring. -/
theorem IsDefectiveColoring.card_same_color_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d q : ℕ} {f : V → ℕ} (h : IsDefectiveColoring G d q f) (u : V) :
    ((G.neighborFinset u).filter fun w ↦ f w = f u).card ≤ d :=
  h.2 u

/-- A `0`-defective `q`-coloring is a proper `q`-coloring. -/
theorem isDefectiveColoring_zero_iff {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (q : ℕ) (f : V → ℕ) :
    IsDefectiveColoring G 0 q f ↔ (∀ u, f u < q) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  unfold IsDefectiveColoring
  constructor
  · rintro ⟨hlt, hdef⟩
    refine ⟨hlt, fun u v huv heq ↦ ?_⟩
    have h0 := hdef u
    have hmem : v ∈ (G.neighborFinset u).filter fun w ↦ f w = f u :=
      Finset.mem_filter.2 ⟨(G.mem_neighborFinset u v).2 huv, heq.symm⟩
    have hpos : 0 < ((G.neighborFinset u).filter fun w ↦ f w = f u).card :=
      Finset.card_pos.2 ⟨v, hmem⟩
    omega
  · rintro ⟨hlt, hne⟩
    refine ⟨hlt, fun u ↦ ?_⟩
    have hempty : ((G.neighborFinset u).filter fun w ↦ f w = f u) = ∅ := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false,
        not_and]
      intro hadj heq
      exact hne u w hadj heq.symm
    rw [hempty, Finset.card_empty]

/-! ### Base-`q` Polynomial Evaluation over `ZMod q` -/

/-- Evaluate a coefficient vector `c : Fin (r + 1) → ZMod q` at `x : ZMod q`. -/
private def evalVec {q : ℕ} : ∀ {r : ℕ}, (Fin (r + 1) → ZMod q) → ZMod q → ZMod q
  | r, c, x => ∑ i : Fin (r + 1), c i * x ^ (i : ℕ)

private theorem geom_diff_mul {q : ℕ} (x y : ZMod q) :
    ∀ n : ℕ, (x - y) * (∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) = x ^ n - y ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := geom_diff_mul x y n
    have hsplit : ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j) =
        (∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) * y + x ^ n := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.1 hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    calc (x - y) * ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j)
        = ((x - y) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) * y + (x - y) * x ^ n := by
          rw [hsplit]; ring
      _ = (x ^ n - y ^ n) * y + (x - y) * x ^ n := by rw [ih]
      _ = x ^ (n + 1) - y ^ (n + 1) := by rw [pow_succ, pow_succ]; ring

private theorem card_evalVec_roots_le {q : ℕ} [NeZero q] (hq : Nat.Prime q) :
    ∀ {r : ℕ} (c : Fin (r + 1) → ZMod q), (∃ i, c i ≠ 0) →
      (Finset.univ.filter fun x : ZMod q ↦ evalVec c x = 0).card ≤ r
  | 0, c, ⟨i, hi⟩ => by
    have h0 : c 0 ≠ 0 := by
      have : i = 0 := Fin.ext (by omega)
      rwa [this] at hi
    have hempty : (Finset.univ.filter fun x : ZMod q ↦ evalVec c x = 0) = ∅ := by
      ext x
      simp [evalVec, h0]
    rw [hempty, Finset.card_empty]
  | r + 1, c, hne => by
    have : Fact q.Prime := ⟨hq⟩
    by_cases hlead : c (Fin.last (r + 1)) = 0
    · let c' : Fin (r + 1) → ZMod q := fun i ↦ c i.castSucc
      have hne' : ∃ i, c' i ≠ 0 := by
        obtain ⟨i, hi⟩ := hne
        refine Fin.lastCases ?_ (fun j ↦ ?_) i hi
        · intro hl; exact (hl hlead).elim
        · intro hj; exact ⟨j, hj⟩
      have heq : ∀ x : ZMod q, evalVec c x = evalVec c' x := fun x ↦ by
        simp only [evalVec]
        have hsum1 : ∑ i : Fin (r + 2), c i * x ^ (i : ℕ) =
            ∑ k ∈ Finset.range (r + 2), if hk : k < r + 2 then c ⟨k, hk⟩ * x ^ k else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [i.isLt]
        have hsum2 : ∑ i : Fin (r + 1), c' i * x ^ (i : ℕ) =
            ∑ k ∈ Finset.range (r + 1), if hk : k < r + 1 then c' ⟨k, hk⟩ * x ^ k else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [i.isLt]
        rw [hsum1, hsum2, Finset.sum_range_succ]
        split_ifs with hlt
        · have hlast : c ⟨r + 1, hlt⟩ = 0 := hlead
          rw [hlast, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkl : k < r + 1 := Finset.mem_range.1 hk
          simp [hkl, Nat.lt_succ_of_lt hkl, c']
        · exact (hlt (Nat.lt_succ_self _)).elim
      simp_rw [heq]
      exact (card_evalVec_roots_le hq c' hne').trans (Nat.le_succ r)
    · by_cases hroot : ∃ x₀ : ZMod q, evalVec c x₀ = 0
      · obtain ⟨x₀, hx₀⟩ := hroot
        let d : Fin (r + 1) → ZMod q := fun j ↦
          ∑ i : Fin (r + 2), if j.val < i.val then c i * x₀ ^ (i.val - 1 - j.val) else 0
        have hd_last : d (Fin.last r) = c (Fin.last (r + 1)) := by
          simp only [d, Fin.val_last]
          rw [Finset.sum_eq_single (Fin.last (r + 1))]
          · simp
          · intro i _ hi
            have hnot : ¬ r < i.val := by
              have := i.isLt
              have hval_ne : i.val ≠ r + 1 := fun hv ↦ hi (Fin.ext hv)
              omega
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hd_ne : ∃ j, d j ≠ 0 := ⟨Fin.last r, hd_last ▸ hlead⟩
        have hfac : ∀ x : ZMod q, evalVec c x = (x - x₀) * evalVec d x := fun x ↦ by
          have hsub : evalVec c x = evalVec c x - evalVec c x₀ := by rw [hx₀, sub_zero]
          rw [hsub, evalVec, evalVec, ← Finset.sum_sub_distrib]
          have h1 : ∑ i : Fin (r + 2), (c i * x ^ (i : ℕ) - c i * x₀ ^ (i : ℕ)) =
              (x - x₀) * ∑ i : Fin (r + 2), ∑ j ∈ Finset.range (i : ℕ),
                c i * x₀ ^ ((i : ℕ) - 1 - j) * x ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc c i * x ^ (i : ℕ) - c i * x₀ ^ (i : ℕ)
                = c i * (x ^ (i : ℕ) - x₀ ^ (i : ℕ)) := by ring
              _ = c i * ((x - x₀) * ∑ j ∈ Finset.range (i : ℕ),
                    x ^ j * x₀ ^ ((i : ℕ) - 1 - j)) := by rw [geom_diff_mul]
              _ = (x - x₀) * ∑ j ∈ Finset.range (i : ℕ),
                    c i * x₀ ^ ((i : ℕ) - 1 - j) * x ^ j := by
                  rw [mul_left_comm, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1]
          congr 1
          have h2 : ∀ i : Fin (r + 2),
              ∑ j ∈ Finset.range (i : ℕ), c i * x₀ ^ ((i : ℕ) - 1 - j) * x ^ j =
              ∑ j : Fin (r + 1), if j.val < i.val then
                c i * x₀ ^ ((i : ℕ) - 1 - j.val) * x ^ j.val else 0 := fun i ↦ by
            rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < i.val then
              c i * x₀ ^ ((i : ℕ) - 1 - j) * x ^ j else 0)]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j
            simp only [Finset.mem_range, Finset.mem_filter]
            omega
          simp_rw [h2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
        have hsub : (Finset.univ.filter fun x : ZMod q ↦ evalVec c x = 0) ⊆
            insert x₀ (Finset.univ.filter fun x : ZMod q ↦ evalVec d x = 0) := by
          intro x hx
          have h0 : evalVec c x = 0 := (Finset.mem_filter.1 hx).2
          rw [hfac x, mul_eq_zero, sub_eq_zero] at h0
          rcases h0 with hxx | hd0
          · rw [hxx]; exact Finset.mem_insert_self x₀ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ x, hd0⟩)
        exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
          (Nat.add_le_add_right (card_evalVec_roots_le hq d hd_ne) 1)
      · push Not at hroot
        have hempty : (Finset.univ.filter fun x : ZMod q ↦ evalVec c x = 0) = ∅ := by
          ext x; simp [hroot x]
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _

/-- Base-`q` digit vector `Fin (r + 1) → ZMod q` of a natural number `c`. -/
private def digitsOfNat (q r c : ℕ) : Fin (r + 1) → ZMod q :=
  fun i ↦ (((c / q ^ i.val) % q : ℕ) : ZMod q)

/-- Evaluate the base-`q` polynomial of `c` of degree `≤ r` at `x : ZMod q`. -/
private def evalNatPoly (q r c : ℕ) (x : ZMod q) : ZMod q :=
  evalVec (digitsOfNat q r c) x

private theorem nat_eq_of_base_digits_eq {q : ℕ} (hq : 0 < q) :
    ∀ {r a b : ℕ}, a < q ^ (r + 1) → b < q ^ (r + 1) →
      (∀ i < r + 1, (a / q ^ i) % q = (b / q ^ i) % q) → a = b
  | 0, a, b, ha, hb, h => by
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    rw [pow_one] at ha hb
    rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, h0]
  | r + 1, a, b, ha, hb, h => by
    have hdiv_a : a / q < q ^ (r + 1) := by
      rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]
      exact ha
    have hdiv_b : b / q < q ^ (r + 1) := by
      rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]
      exact hb
    have hdiv_eq : a / q = b / q := by
      refine nat_eq_of_base_digits_eq hq hdiv_a hdiv_b fun i hi ↦ ?_
      have hi1 := h (i + 1) (by omega)
      have hpa : a / q / q ^ i = a / q ^ (i + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hpb : b / q / q ^ i = b / q ^ (i + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      rw [hpa, hpb]
      exact hi1
    have hmod_eq : a % q = b % q := by
      have h0 := h 0 (by omega)
      simpa using h0
    rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hdiv_eq, hmod_eq]

private theorem digitsOfNat_ne_of_ne {q r a b : ℕ} (hq : 0 < q)
    (ha : a < q ^ (r + 1)) (hb : b < q ^ (r + 1)) (hne : a ≠ b) :
    digitsOfNat q r a ≠ digitsOfNat q r b := by
  intro heq
  apply hne
  refine nat_eq_of_base_digits_eq hq ha hb fun i hi ↦ ?_
  have hi_eq := congrFun heq ⟨i, hi⟩
  have hval := congrArg ZMod.val hi_eq
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  simp only [digitsOfNat] at hval
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq), ZMod.val_natCast_of_lt (Nat.mod_lt _ hq)] at hval
  exact hval

private theorem card_poly_collisions_le {q r a b : ℕ} [NeZero q] (hq : Nat.Prime q)
    (ha : a < q ^ (r + 1)) (hb : b < q ^ (r + 1)) (hne : a ≠ b) :
    (Finset.univ.filter fun x : ZMod q ↦
      evalNatPoly q r a x = evalNatPoly q r b x).card ≤ r := by
  have hcd : digitsOfNat q r a ≠ digitsOfNat q r b := digitsOfNat_ne_of_ne hq.pos ha hb hne
  let diff : Fin (r + 1) → ZMod q := fun i ↦ digitsOfNat q r a i - digitsOfNat q r b i
  have hdiff_ne : ∃ i, diff i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hcd
    funext i
    exact sub_eq_zero.1 (hall i)
  have heq : (Finset.univ.filter fun x : ZMod q ↦
      evalNatPoly q r a x = evalNatPoly q r b x) =
      (Finset.univ.filter fun x : ZMod q ↦ evalVec diff x = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← sub_eq_zero]
    have hsub : evalNatPoly q r a x - evalNatPoly q r b x = evalVec diff x := by
      simp only [evalNatPoly, evalVec, diff, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub]
  rw [heq]
  exact card_evalVec_roots_le hq diff hdiff_ne

/-! ### One-Round Polynomial Color Reduction Step -/

/-- Number of neighbors in `nbrs` whose degree-`r` polynomial over `ZMod q` agrees with `own`'s
polynomial at evaluation point `x`. -/
private noncomputable def polyCollCount (q r own : ℕ) (nbrs : Multiset ℕ) (x : ZMod q) : ℕ :=
  (nbrs.filter fun b ↦ evalNatPoly q r b x = evalNatPoly q r own x).card

/-- Choose an evaluation point `x : ZMod q` minimizing `polyCollCount q r own nbrs x`. -/
private noncomputable def polyBestPoint (q r own : ℕ) (nbrs : Multiset ℕ)
    (hq : 0 < q) : ZMod q :=
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  (Finset.univ.exists_min_image (polyCollCount q r own nbrs) Finset.univ_nonempty).choose

private theorem polyCollCount_bestPoint_le (q r own : ℕ) (nbrs : Multiset ℕ) (hq : 0 < q)
    (x : ZMod q) :
    polyCollCount q r own nbrs (polyBestPoint q r own nbrs hq) ≤
      polyCollCount q r own nbrs x := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  exact (Finset.univ.exists_min_image (polyCollCount q r own nbrs)
    Finset.univ_nonempty).choose_spec.2 x (Finset.mem_univ x)

/-- One-round polynomial color-reduction local step: picks `x = polyBestPoint q r own nbrs` and
encodes the pair `(x.val, (evalNatPoly q r own x).val)` into `{0, …, q² - 1}`. -/
private noncomputable def polyStep (q r : ℕ) (hq : 0 < q) (own : ℕ) (nbrs : Multiset ℕ) : ℕ :=
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let x := polyBestPoint q r own nbrs hq
  x.val * q + (evalNatPoly q r own x).val

private theorem polyStep_lt (q r : ℕ) (hq : 0 < q) (own : ℕ) (nbrs : Multiset ℕ) :
    polyStep q r hq own nbrs < q ^ 2 := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  unfold polyStep
  set x := polyBestPoint q r own nbrs hq
  have hx : x.val < q := ZMod.val_lt x
  have hy : (evalNatPoly q r own x).val < q := ZMod.val_lt _
  have hmul : (x.val + 1) * q ≤ q * q := Nat.mul_le_mul_right q hx
  rw [pow_two]
  linarith

/-- One-round polynomial color reduction as a sleeping protocol. -/
private noncomputable def polyStepProtocol (q r : ℕ) (hq : 0 < q) :
    SleepingProtocol ℕ ℕ ℕ ℕ :=
  SleepingProtocol.ofBroadcast
    (Cslib.Distributed.LocalGraph.BroadcastProtocol.fullInfo id
      (fun _ own ms ↦ polyStep q r hq own ms) id)

/-- In 1 round, `polyStepProtocol q r` maps any `d`-defective `q ^ (r + 1)`-coloring on a graph of
maximum degree `≤ Δ` to a `(d + (r * Δ) / q)`-defective `q²`-coloring. -/
private theorem polyStepProtocol_run {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {q r Δ d : ℕ} (hq : Nat.Prime q) (hdeg : ∀ u, G.degree u ≤ Δ)
    {f : V → ℕ} (hf : IsDefectiveColoring G d (q ^ (r + 1)) f) :
    IsDefectiveColoring G (d + (r * Δ) / q) (q ^ 2)
      ((polyStepProtocol q r hq.pos).run G f 1) := by
  classical
  have : NeZero q := ⟨Nat.ne_of_gt hq.pos⟩
  have hrun : ∀ u, (polyStepProtocol q r hq.pos).run G f 1 u =
      polyStep q r hq.pos (f u) ((G.neighborFinset u).val.map f) := fun u ↦ by
    rw [polyStepProtocol, SleepingProtocol.ofBroadcast_run]
    rfl
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [hrun u]
    exact polyStep_lt q r hq.pos _ _
  · set x₀ : ZMod q := polyBestPoint q r (f u) ((G.neighborFinset u).val.map f) hq.pos
    have hsub : ((G.neighborFinset u).filter fun w ↦
        (polyStepProtocol q r hq.pos).run G f 1 w =
          (polyStepProtocol q r hq.pos).run G f 1 u) ⊆
        ((G.neighborFinset u).filter fun w ↦
          evalNatPoly q r (f w) x₀ = evalNatPoly q r (f u) x₀) := by
      intro w hw
      obtain ⟨hw_nbr, heq⟩ := Finset.mem_filter.1 hw
      rw [hrun w, hrun u] at heq
      unfold polyStep at heq
      dsimp only at heq
      set xw : ZMod q := polyBestPoint q r (f w) ((G.neighborFinset w).val.map f) hq.pos
      have hyw : (evalNatPoly q r (f w) xw).val < q := ZMod.val_lt _
      have hyu : (evalNatPoly q r (f u) x₀).val < q := ZMod.val_lt _
      have hx_val : xw.val = x₀.val := by
        have hd := congrArg (· / q) heq
        change (xw.val * q + (evalNatPoly q r (f w) xw).val) / q =
          (x₀.val * q + (evalNatPoly q r (f u) x₀).val) / q at hd
        rw [Nat.mul_comm xw.val q, Nat.mul_comm x₀.val q,
          Nat.mul_add_div hq.pos, Nat.mul_add_div hq.pos,
          Nat.div_eq_of_lt hyw, Nat.div_eq_of_lt hyu] at hd
        omega
      have hx_eq : xw = x₀ := ZMod.val_injective q hx_val
      have hy_val : (evalNatPoly q r (f w) x₀).val = (evalNatPoly q r (f u) x₀).val := by
        change xw.val * q + (evalNatPoly q r (f w) xw).val =
          x₀.val * q + (evalNatPoly q r (f u) x₀).val at heq
        rw [hx_eq] at heq
        omega
      exact Finset.mem_filter.2 ⟨hw_nbr, ZMod.val_injective q hy_val⟩
    have hcard_le : ((G.neighborFinset u).filter fun w ↦
        evalNatPoly q r (f w) x₀ = evalNatPoly q r (f u) x₀).card ≤
        d + (r * Δ) / q := by
      let bad := (G.neighborFinset u).filter fun w ↦ f w = f u
      let good := (G.neighborFinset u).filter fun w ↦ f w ≠ f u
      have hcard_eq_coll : ∀ x : ZMod q,
          polyCollCount q r (f u) ((G.neighborFinset u).val.map f) x =
            ((G.neighborFinset u).filter fun w ↦
              evalNatPoly q r (f w) x = evalNatPoly q r (f u) x).card := fun x ↦ by
        unfold polyCollCount
        rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
        rfl
      have hsplit : ∀ x : ZMod q,
          ((G.neighborFinset u).filter fun w ↦
            evalNatPoly q r (f w) x = evalNatPoly q r (f u) x).card =
          bad.card + (good.filter fun w ↦
            evalNatPoly q r (f w) x = evalNatPoly q r (f u) x).card := fun x ↦ by
        have hdisj : Disjoint bad (good.filter fun w ↦
            evalNatPoly q r (f w) x = evalNatPoly q r (f u) x) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact (Finset.mem_filter.1 (Finset.mem_filter.1 hw2).1).2 (Finset.mem_filter.1 hw1).2
        have hunion : bad ∪ (good.filter fun w ↦
            evalNatPoly q r (f w) x = evalNatPoly q r (f u) x) =
            ((G.neighborFinset u).filter fun w ↦
              evalNatPoly q r (f w) x = evalNatPoly q r (f u) x) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_filter, bad, good]
          constructor
          · rintro (⟨hw, heq⟩ | ⟨⟨hw, _⟩, hev⟩)
            · exact ⟨hw, by rw [heq]⟩
            · exact ⟨hw, hev⟩
          · rintro ⟨hw, hev⟩
            by_cases heq : f w = f u
            · exact Or.inl ⟨hw, heq⟩
            · exact Or.inr ⟨⟨hw, heq⟩, hev⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hmin_good : ∀ x : ZMod q,
          (good.filter fun w ↦
            evalNatPoly q r (f w) x₀ = evalNatPoly q r (f u) x₀).card ≤
          (good.filter fun w ↦
            evalNatPoly q r (f w) x = evalNatPoly q r (f u) x).card := fun x ↦ by
        have hle := polyCollCount_bestPoint_le q r (f u) ((G.neighborFinset u).val.map f) hq.pos x
        rw [hcard_eq_coll x₀, hcard_eq_coll x, hsplit x₀, hsplit x] at hle
        omega
      have hsum_le : q * (good.filter fun w ↦
          evalNatPoly q r (f w) x₀ = evalNatPoly q r (f u) x₀).card ≤ r * Δ := by
        calc q * (good.filter fun w ↦
              evalNatPoly q r (f w) x₀ = evalNatPoly q r (f u) x₀).card
            = ∑ _x : ZMod q, (good.filter fun w ↦
                evalNatPoly q r (f w) x₀ = evalNatPoly q r (f u) x₀).card := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
          _ ≤ ∑ x : ZMod q, (good.filter fun w ↦
                evalNatPoly q r (f w) x = evalNatPoly q r (f u) x).card :=
              Finset.sum_le_sum fun x _ ↦ hmin_good x
          _ = ∑ x : ZMod q, ∑ w ∈ good,
                if evalNatPoly q r (f w) x = evalNatPoly q r (f u) x then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.card_filter]
          _ = ∑ w ∈ good, ∑ x : ZMod q,
                if evalNatPoly q r (f w) x = evalNatPoly q r (f u) x then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ w ∈ good, (Finset.univ.filter fun x : ZMod q ↦
                evalNatPoly q r (f w) x = evalNatPoly q r (f u) x).card := by
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [Finset.card_filter]
          _ ≤ ∑ _w ∈ good, r := by
              refine Finset.sum_le_sum fun w hw ↦ ?_
              exact card_poly_collisions_le hq (hf.1 w) (hf.1 u) (Finset.mem_filter.1 hw).2
          _ = good.card * r := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ Δ * r := by
              refine Nat.mul_le_mul_right r ?_
              exact (Finset.card_filter_le _ _).trans
                ((G.card_neighborFinset_eq_degree u).trans_le (hdeg u))
          _ = r * Δ := mul_comm Δ r
      have hgood_le : (good.filter fun w ↦
          evalNatPoly q r (f w) x₀ = evalNatPoly q r (f u) x₀).card ≤ (r * Δ) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos, mul_comm]
        exact hsum_le
      rw [hsplit x₀]
      exact Nat.add_le_add (hf.2 u) hgood_le
    exact (Finset.card_le_card hsub).trans hcard_le

/-! ### Elementary Pure-`ℕ` Bertrand's Postulate -/

/-- Product of primes `≤ n` (primorial). -/
private def primProd (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

private theorem choose_mid_le_four_pow (m : ℕ) : (2 * m + 1).choose m ≤ 4 ^ m := by
  have hsum := Nat.sum_range_choose (2 * m + 1)
  have hpair : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ (2 * m + 1).choose k) hsub
    simpa [Finset.sum_pair (by omega : m ≠ m + 1)] using hle
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm]
  rw [hsum, hsymm, hpow] at hpair
  omega

private theorem coprime_prod_primes {a : ℕ} (ha_p : a.Prime) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a ≠ p) : Nat.Coprime a (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb iht =>
    rw [Finset.prod_insert hb]
    have hb_spec := hs b (Finset.mem_insert_self b t)
    exact ((Nat.coprime_primes ha_p hb_spec.1).2 hb_spec.2).mul_right
      (iht fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))

private theorem prod_primes_dvd_nat (s : Finset ℕ) {n : ℕ}
    (hp : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ n) : (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hp a (Finset.mem_insert_self a s)
    have hcop := coprime_prod_primes ha_p s fun p hps ↦
      ⟨hp p (Finset.mem_insert_of_mem hps), fun h ↦ ha (h ▸ hps)⟩
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (fun p h ↦ hp p (Finset.mem_insert_of_mem h))
        (fun p h ↦ hd p (Finset.mem_insert_of_mem h)))

private theorem primProd_add_le {m n : ℕ} (h : n ≤ m) :
    primProd (m + n) ≤ primProd m * (m + n).choose m := by
  have hsplit : primProd (m + n) =
      primProd m * ∏ p ∈ (Finset.Ico (m + 1) (m + n + 1)).filter Nat.Prime, p := by
    unfold primProd
    have hunion : Finset.range (m + n + 1) =
        Finset.range (m + 1) ∪ Finset.Ico (m + 1) (m + n + 1) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint ((Finset.range (m + 1)).filter Nat.Prime)
        ((Finset.Ico (m + 1) (m + n + 1)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_range.1 (Finset.mem_filter.1 hx1).1)
      have h2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hx2).1).1
      omega
    rw [hunion, Finset.filter_union, Finset.prod_union hdisj]
  have hdvd : (∏ p ∈ (Finset.Ico (m + 1) (m + n + 1)).filter Nat.Prime, p) ∣
      (m + n).choose m := by
    refine prod_primes_dvd_nat _ (fun _ hp ↦ (Finset.mem_filter.1 hp).2) fun p hp ↦ ?_
    obtain ⟨hico, hpr⟩ := Finset.mem_filter.1 hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.1 hico
    exact hpr.dvd_choose_add (by omega) (by omega) (by omega)
  rw [hsplit]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd)

private theorem primProd_le_four_pow : ∀ n : ℕ, primProd n ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hlt | hge
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hnotp : ¬ Nat.Prime (k + k) := fun hp ↦ by
          have h2 : 2 ∣ k + k := ⟨k, by omega⟩
          have := (Nat.dvd_prime hp).1 h2
          omega
        have heq : primProd (k + k) = primProd (k + k - 1) := by
          unfold primProd
          have : k + k + 1 = (k + k - 1 + 1) + 1 := by omega
          rw [this, Finset.range_add_one, Finset.filter_insert]
          have : k + k - 1 + 1 = k + k := by omega
          rw [this, ite_eq_right fun h ↦ (hnotp h).elim]
        rw [heq]
        exact (ih (k + k - 1) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      · have hstep := primProd_add_le (m := k + 1) (n := k) (by omega)
        have h1 : k + 1 + k = 2 * k + 1 := by omega
        rw [h1] at hstep
        have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
          have := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
          simpa [show 2 * k + 1 - k = k + 1 by omega] using this
        rw [hsymm] at hstep
        calc primProd (2 * k + 1)
            ≤ primProd (k + 1) * (2 * k + 1).choose k := hstep
          _ ≤ 4 ^ (k + 1) * 4 ^ k :=
              Nat.mul_le_mul (ih (k + 1) (by omega)) (choose_mid_le_four_pow k)
          _ = 4 ^ (2 * k + 1) := by rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega]

private theorem bertrand_exp_aux : ∀ m : ℕ,
    (2 ^ (m + 7) + 1) * (2 * m + 14) ≤ 2 * (2 ^ (2 * m + 12) / 3) ∧
    (2 ^ (m + 8) + 1) * (2 * m + 15) ≤ 2 * (2 ^ (2 * m + 13) / 3) := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h1 : 2 ^ (m + 1 + 7) = 2 * 2 ^ (m + 7) := by
      rw [show m + 1 + 7 = (m + 7) + 1 by omega, pow_succ, mul_comm]
    have h2 : 2 ^ (m + 1 + 8) = 2 * 2 ^ (m + 8) := by
      rw [show m + 1 + 8 = (m + 8) + 1 by omega, pow_succ, mul_comm]
    have h3 : 2 ^ (2 * (m + 1) + 12) = 4 * 2 ^ (2 * m + 12) := by
      rw [show 2 * (m + 1) + 12 = (2 * m + 12) + 2 by omega, pow_add]; ring
    have h4 : 2 ^ (2 * (m + 1) + 13) = 4 * 2 ^ (2 * m + 13) := by
      rw [show 2 * (m + 1) + 13 = (2 * m + 13) + 2 by omega, pow_add]; ring
    have h5 : 4 * (2 ^ (2 * m + 12) / 3) ≤ (4 * 2 ^ (2 * m + 12)) / 3 := by omega
    have h6 : 4 * (2 ^ (2 * m + 13) / 3) ≤ (4 * 2 ^ (2 * m + 13)) / 3 := by omega
    constructor
    · rw [h1, h3]
      have hxm : 0 ≤ 2 ^ (m + 7) * m := Nat.zero_le _
      have hstep : (2 * 2 ^ (m + 7) + 1) * (2 * (m + 1) + 14) ≤
          4 * ((2 ^ (m + 7) + 1) * (2 * m + 14)) := by
        have : 4 * ((2 ^ (m + 7) + 1) * (2 * m + 14)) =
            (2 * 2 ^ (m + 7) + 1) * (2 * (m + 1) + 14) +
              (4 * (2 ^ (m + 7) * m) + 24 * 2 ^ (m + 7) + 6 * m + 40) := by ring
        omega
      omega
    · rw [h2, h4]
      have hxm : 0 ≤ 2 ^ (m + 8) * m := Nat.zero_le _
      have hstep : (2 * 2 ^ (m + 8) + 1) * (2 * (m + 1) + 15) ≤
          4 * ((2 ^ (m + 8) + 1) * (2 * m + 15)) := by
        have : 4 * ((2 ^ (m + 8) + 1) * (2 * m + 15)) =
            (2 * 2 ^ (m + 8) + 1) * (2 * (m + 1) + 15) +
              (4 * (2 ^ (m + 8) * m) + 26 * 2 ^ (m + 8) + 6 * m + 43) := by ring
        omega
      omega

private theorem bertrand_main_ineq {n : ℕ} (hn : 4097 ≤ n) :
    n * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  set k := Nat.clog 2 (2 * n)
  have hk_ge : 14 ≤ k := by
    by_contra hlt
    have hle : 2 * n ≤ 2 ^ 13 :=
      (Nat.le_pow_clog (by omega) (2 * n)).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have h2n_gt : 2 ^ (k - 1) < 2 * n := Nat.pow_pred_clog_lt_self (b := 2) (by omega)
  have h2n_le : 2 * n ≤ 2 ^ k := Nat.le_pow_clog (by omega) (2 * n)
  have hn_ge : 2 ^ (k - 2) ≤ n := by
    have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, mul_comm]
    omega
  have hsqrt_le : Nat.sqrt (2 * n) ≤ 2 ^ ((k + 1) / 2) := by
    by_contra hgt
    have hge1 : 2 ^ ((k + 1) / 2) + 1 ≤ Nat.sqrt (2 * n) := by omega
    have hsq1 : (2 ^ ((k + 1) / 2) + 1) * (2 ^ ((k + 1) / 2) + 1) ≤ 2 * n :=
      (Nat.mul_le_mul hge1 hge1).trans (Nat.sqrt_le (2 * n))
    have hsq2 : 2 ^ k ≤ 2 ^ ((k + 1) / 2) * 2 ^ ((k + 1) / 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : 2 ^ ((k + 1) / 2) * 2 ^ ((k + 1) / 2) <
        (2 ^ ((k + 1) / 2) + 1) * (2 ^ ((k + 1) / 2) + 1) := by
      have : (2 ^ ((k + 1) / 2) + 1) * (2 ^ ((k + 1) / 2) + 1) =
          2 ^ ((k + 1) / 2) * 2 ^ ((k + 1) / 2) + 2 * 2 ^ ((k + 1) / 2) + 1 := by ring
      omega
    omega
  have hexp_le : (Nat.sqrt (2 * n) + 1) * k ≤ 2 * (n / 3) := by
    have hk_bound : (2 ^ ((k + 1) / 2) + 1) * k ≤ 2 * (2 ^ (k - 2) / 3) := by
      rcases Nat.even_or_odd (k - 14) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hk_eq : k = 2 * m + 14 := by omega
        rw [hk_eq]
        have h1 : (2 * m + 14 + 1) / 2 = m + 7 := by omega
        have h2 : 2 * m + 14 - 2 = 2 * m + 12 := by omega
        rw [h1, h2]
        exact (bertrand_exp_aux m).1
      · have hk_eq : k = 2 * m + 15 := by omega
        rw [hk_eq]
        have h1 : (2 * m + 15 + 1) / 2 = m + 8 := by omega
        have h2 : 2 * m + 15 - 2 = 2 * m + 13 := by omega
        rw [h1, h2]
        exact (bertrand_exp_aux m).2
    have hmon1 : (Nat.sqrt (2 * n) + 1) * k ≤ (2 ^ ((k + 1) / 2) + 1) * k :=
      Nat.mul_le_mul_right k (Nat.add_le_add_right hsqrt_le 1)
    have hmon2 : 2 ^ (k - 2) / 3 ≤ n / 3 := Nat.div_le_div_right hn_ge
    omega
  have hpart : n * (2 * n) ^ Nat.sqrt (2 * n) ≤ 4 ^ (n - 2 * n / 3) := by
    have h1 : n * (2 * n) ^ Nat.sqrt (2 * n) ≤ (2 ^ k) ^ (Nat.sqrt (2 * n) + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2n_le _)
    have h2 : (2 ^ k) ^ (Nat.sqrt (2 * n) + 1) = 2 ^ ((Nat.sqrt (2 * n) + 1) * k) := by
      rw [← pow_mul, mul_comm]
    have h3 : 2 ^ (2 * (n - 2 * n / 3)) = 4 ^ (n - 2 * n / 3) := by
      rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    rw [← h3]
    exact (h1.trans_eq h2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc n * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)
      ≤ 4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3) := Nat.mul_le_mul_right _ hpart
    _ = 4 ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

private theorem exists_prime_lt_and_le_two_mul_large {n : ℕ} (hn : 4097 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
  have h4 := Nat.four_pow_lt_mul_centralBinom n (by omega)
  by_contra hno
  push Not at hno
  have hcb_fac : n.centralBinom =
      ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ n.centralBinom.factorization p := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun x hx h2x ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hx h2x
    have h3x : 2 * n < 3 * x := by omega
    by_cases hxp : x.Prime
    · have hxn : x ≤ n := by
        by_contra hgt
        have := hno x hxp (by omega)
        omega
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hxn h3x, pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hxp, pow_zero]
  let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  have hcb_S : n.centralBinom = ∏ p ∈ S, p ^ n.centralBinom.factorization p := by
    conv_lhs => rw [hcb_fac]
    symm
    apply Finset.prod_subset (Finset.filter_subset Nat.Prime _)
    intro p hp hnot
    have hnp : ¬ p.Prime := fun hpr ↦ hnot (Finset.mem_filter.2 ⟨hp, hpr⟩)
    rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
  have hcb_le : n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    have hprod_split : (∏ p ∈ S, p ^ n.centralBinom.factorization p) =
        (∏ p ∈ S.filter (· ≤ Nat.sqrt (2 * n)), p ^ n.centralBinom.factorization p) *
        (∏ p ∈ S.filter (fun p ↦ ¬ p ≤ Nat.sqrt (2 * n)), p ^ n.centralBinom.factorization p) := by
      rw [← Finset.prod_union (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1),
        Finset.filter_union_filter_not_eq]
    rw [hcb_S, hprod_split]
    refine Nat.mul_le_mul ?_ ?_
    · calc ∏ p ∈ S.filter (· ≤ Nat.sqrt (2 * n)), p ^ n.centralBinom.factorization p
          ≤ ∏ _p ∈ S.filter (· ≤ Nat.sqrt (2 * n)), (2 * n) := by
            refine Finset.prod_le_prod fun p _ ↦ ?_
            rw [Nat.centralBinom_eq_two_mul_choose]
            exact Nat.pow_factorization_choose_le (by omega)
        _ = (2 * n) ^ (S.filter (· ≤ Nat.sqrt (2 * n))).card := Finset.prod_const _
        _ ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            have hsub : S.filter (· ≤ Nat.sqrt (2 * n)) ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) := by
              intro p hp
              obtain ⟨hpS, hple⟩ := Finset.mem_filter.1 hp
              exact Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hpS).2.one_lt.le, hple⟩
            exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
    · calc ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ Nat.sqrt (2 * n)), p ^ n.centralBinom.factorization p
          ≤ ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ Nat.sqrt (2 * n)), p := by
            refine Finset.prod_le_prod fun p hp ↦ ?_
            obtain ⟨hpS, hgt⟩ := Finset.mem_filter.1 hp
            have hpr := (Finset.mem_filter.1 hpS).2
            have hsq : 2 * n < p ^ 2 := by
              have hlt_s : 2 * n < (Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1) :=
                Nat.lt_succ_sqrt (2 * n)
              have hle_p : Nat.sqrt (2 * n) + 1 ≤ p := by omega
              rw [sq]
              exact lt_of_lt_of_le hlt_s (Nat.mul_le_mul hle_p hle_p)
            have hle1 : n.centralBinom.factorization p ≤ 1 := by
              rw [Nat.centralBinom_eq_two_mul_choose]
              exact Nat.factorization_choose_le_one hsq
            calc p ^ n.centralBinom.factorization p ≤ p ^ 1 :=
                  Nat.pow_le_pow_right hpr.pos hle1
              _ = p := pow_one p
        _ ≤ primProd (2 * n / 3) := by
            refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
              fun p hp _ ↦ (Finset.mem_filter.1 hp).2.one_lt.le
        _ ≤ 4 ^ (2 * n / 3) := primProd_le_four_pow (2 * n / 3)
  have hcomb : n * n.centralBinom ≤ 4 ^ n :=
    (Nat.mul_le_mul_left n hcb_le).trans (by
      rw [← mul_assoc]
      exact bertrand_main_ineq hn)
  omega

private theorem exists_prime_lt_and_le_two_mul (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
  by_cases hbig : 4097 ≤ n
  · exact exists_prime_lt_and_le_two_mul_large hbig
  · have step : ∀ (q p : ℕ), p.Prime → p ≤ 2 * q →
        (n < q → ∃ r, r.Prime ∧ n < r ∧ r ≤ 2 * n) → n < p →
        ∃ r, r.Prime ∧ n < r ∧ r ≤ 2 * n := fun q p hp hcov ih hnp ↦ by
      by_cases hnq : n < q
      · exact ih hnq
      · exact ⟨p, hp, hnp, by omega⟩
    exact step 2053 4099 (by norm_num) (by omega) (step 1031 2053 (by norm_num) (by omega)
      (step 521 1031 (by norm_num) (by omega) (step 317 521 (by norm_num) (by omega)
      (step 163 317 (by norm_num) (by omega) (step 83 163 (by norm_num) (by omega)
      (step 43 83 (by norm_num) (by omega) (step 23 43 (by norm_num) (by omega)
      (step 13 23 (by norm_num) (by omega) (step 7 13 (by norm_num) (by omega)
      (step 5 7 (by norm_num) (by omega) (step 3 5 (by norm_num) (by omega)
      (step 2 3 (by norm_num) (by omega)
      (fun h2 ↦ ⟨2, Nat.prime_two, by omega, by omega⟩))))))))))))) (by omega)

/-! ### Iterative Parameter Schedule and `O(log* C)`-Round Convergence -/

/-- Prime selected by Bertrand's postulate in `(n, 2 * n]` for `n > 0`. -/
private noncomputable def bertrandPrime (n : ℕ) (hn : 0 < n) : ℕ :=
  (exists_prime_lt_and_le_two_mul n hn).choose

private theorem bertrandPrime_prime {n : ℕ} (hn : 0 < n) : (bertrandPrime n hn).Prime :=
  (exists_prime_lt_and_le_two_mul n hn).choose_spec.1

private theorem lt_bertrandPrime {n : ℕ} (hn : 0 < n) : n < bertrandPrime n hn :=
  (exists_prime_lt_and_le_two_mul n hn).choose_spec.2.1

private theorem bertrandPrime_le {n : ℕ} (hn : 0 < n) : bertrandPrime n hn ≤ 2 * n :=
  (exists_prime_lt_and_le_two_mul n hn).choose_spec.2.2

/-- Elementary bound: `14 * k ≤ 2 ^ (5 * k) - 1` for `k ≥ 1`. -/
private theorem fourteen_mul_le_two_pow_five_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    14 * k ≤ 2 ^ (5 * k) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ (5 * (m + 1 + 1)) = 32 * 2 ^ (5 * (m + 1)) := by
      have : 5 * (m + 1 + 1) = 5 * (m + 1) + 5 := by ring
      rw [this, pow_add]
      ring
    have hpos : 1 ≤ 2 ^ (5 * (m + 1)) := Nat.one_le_pow _ _ (by omega)
    omega

/-- Elementary bound: `8 * t ≤ 2 ^ t` for `t ≥ 6`. -/
private theorem eight_mul_le_two_pow {t : ℕ} (ht : 6 ≤ t) : 8 * t ≤ 2 ^ t := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 6 := ⟨t - 6, by omega⟩
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 6 = (m + 6) + 1 by omega, pow_succ, mul_comm _ 2]
    omega

/-- Capacity check: for `q ≥ 2` and `b = Nat.log 2 q ≥ 1`, setting `r = L / b` gives
`m ≤ 2 ^ L ≤ q ^ (r + 1)`. -/
private theorem le_pow_div_log_add_one {q m : ℕ} (hq : 2 ≤ q) :
    m ≤ q ^ (Nat.clog 2 m / Nat.log 2 q + 1) := by
  set b := Nat.log 2 q
  set L := Nat.clog 2 m
  have hb_pos : 0 < b := Nat.log_pos (by omega) hq
  have h2b : 2 ^ b ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hL : L ≤ b * (L / b + 1) := by
    have hdm := Nat.div_add_mod L b
    have hmod := Nat.mod_lt L hb_pos
    rw [mul_add, mul_one]
    omega
  calc m ≤ 2 ^ L := Nat.le_pow_clog (by omega) m
    _ ≤ 2 ^ (b * (L / b + 1)) := Nat.pow_le_pow_right (by omega) hL
    _ = (2 ^ b) ^ (L / b + 1) := pow_mul 2 b _
    _ ≤ q ^ (L / b + 1) := Nat.pow_le_pow_left h2b _

/-- One reduction step in the Case-A/B loop: from palette bound `m` (`> (12 * p)^6`) with
`p ≥ 1`, returns `(q, r)` where `q = bertrandPrime (4 * p * clog 2 m)` and
`r = clog 2 m / log 2 q`. -/
private noncomputable def loopPrime (p m : ℕ) (hp : 1 ≤ p) (hm : 2 ≤ m) : ℕ :=
  bertrandPrime (4 * p * Nat.clog 2 m) (by
    have hcl : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by omega) (by omega)
    positivity)

private noncomputable def loopDeg (p m : ℕ) (hp : 1 ≤ p) (hm : 2 ≤ m) : ℕ :=
  Nat.clog 2 m / Nat.log 2 (loopPrime p m hp hm)

private theorem two_le_twelve_mul_pow6 {p : ℕ} (hp : 1 ≤ p) : 2 ≤ (12 * p) ^ 6 :=
  calc 2 ≤ 12 * p := by omega
    _ ≤ (12 * p) ^ 6 := Nat.le_self_pow (by omega) _

/-- Palette bound trajectory for `s` loop steps starting from `m`. -/
private noncomputable def loopPalette (p : ℕ) (hp : 1 ≤ p) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 =>
    let cur := loopPalette p hp m k
    if hcur : (12 * p) ^ 6 < cur then
      (loopPrime p cur hp ((two_le_twelve_mul_pow6 hp).trans hcur.le)) ^ 2
    else
      cur

/-- Two steps of `L ↦ 4 * clog 2 L` drop the `twoTower` height by `1` for `k ≥ 4`. -/
private theorem clog_loopPalette_step_le {p m k : ℕ} (hp : 1 ≤ p)
    (hcur : (12 * p) ^ 6 < loopPalette p hp m k)
    (hbig : (12 * p) ^ 2 ≤ Nat.clog 2 (loopPalette p hp m k)) :
    Nat.clog 2 (loopPalette p hp m (k + 1)) ≤
      4 * Nat.clog 2 (Nat.clog 2 (loopPalette p hp m k)) := by
  set cur := loopPalette p hp m k
  set L := Nat.clog 2 cur
  have hcur2 : 2 ≤ cur := (two_le_twelve_mul_pow6 hp).trans hcur.le
  have hnext : loopPalette p hp m (k + 1) = (loopPrime p cur hp hcur2) ^ 2 := by
    dsimp only [loopPalette]
    split_ifs with h
    · rfl
    · exact (h hcur).elim
  rw [hnext]
  have hq_le : loopPrime p cur hp hcur2 ≤ 8 * p * L := by
    unfold loopPrime
    have := bertrandPrime_le (n := 4 * p * L) (by
      have : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
      positivity)
    linarith
  have h8p_le : 8 * p ≤ L := by
    have : 12 * p ≤ (12 * p) ^ 2 := Nat.le_self_pow (by omega) _
    omega
  have hq_le_L2 : loopPrime p cur hp hcur2 ≤ L ^ 2 := by
    calc loopPrime p cur hp hcur2 ≤ 8 * p * L := hq_le
      _ ≤ L * L := Nat.mul_le_mul_right L h8p_le
      _ = L ^ 2 := (sq L).symm
  have hpow4 : (loopPrime p cur hp hcur2) ^ 2 ≤ 2 ^ (4 * Nat.clog 2 L) := by
    calc (loopPrime p cur hp hcur2) ^ 2 ≤ (L ^ 2) ^ 2 := Nat.pow_le_pow_left hq_le_L2 2
      _ = L ^ 4 := by ring
      _ ≤ (2 ^ Nat.clog 2 L) ^ 4 := Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) L) 4
      _ = 2 ^ (4 * Nat.clog 2 L) := by rw [← pow_mul, mul_comm]
  exact Nat.clog_le_of_le_pow hpow4

/-- Once `Nat.clog 2 cur < (12 * p) ^ 2`, one single loop step lands inside `≤ (12 * p) ^ 6`. -/
private theorem loopPalette_caseB_le {p m k : ℕ} (hp : 1 ≤ p)
    (hcur : (12 * p) ^ 6 < loopPalette p hp m k)
    (hsmall : Nat.clog 2 (loopPalette p hp m k) < (12 * p) ^ 2) :
    loopPalette p hp m (k + 1) ≤ (12 * p) ^ 6 := by
  set cur := loopPalette p hp m k
  set L := Nat.clog 2 cur
  have hcur2 : 2 ≤ cur := (two_le_twelve_mul_pow6 hp).trans hcur.le
  have hnext : loopPalette p hp m (k + 1) = (loopPrime p cur hp hcur2) ^ 2 := by
    dsimp only [loopPalette]
    split_ifs with h
    · rfl
    · exact (h hcur).elim
  rw [hnext]
  have hq_le : loopPrime p cur hp hcur2 ≤ 8 * p * L := by
    unfold loopPrime
    have := bertrandPrime_le (n := 4 * p * L) (by
      have : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
      positivity)
    linarith
  have hq_le3 : loopPrime p cur hp hcur2 ≤ (12 * p) ^ 3 := by
    calc loopPrime p cur hp hcur2 ≤ 8 * p * L := hq_le
      _ ≤ 8 * p * (12 * p) ^ 2 := Nat.mul_le_mul_left _ (Nat.le_of_lt hsmall)
      _ ≤ (12 * p) ^ 3 := by
        have : 8 * p * (12 * p) ^ 2 = 1152 * p ^ 3 := by ring
        have : (12 * p) ^ 3 = 1728 * p ^ 3 := by ring
        omega
  calc (loopPrime p cur hp hcur2) ^ 2 ≤ ((12 * p) ^ 3) ^ 2 := Nat.pow_le_pow_left hq_le3 2
    _ = (12 * p) ^ 6 := by ring

/-- Once `loopPalette` reaches `≤ (12 * p) ^ 6`, it stays `≤ (12 * p) ^ 6` forever. -/
private theorem loopPalette_stable {p m k : ℕ} (hp : 1 ≤ p)
    (hle : loopPalette p hp m k ≤ (12 * p) ^ 6) :
    ∀ j, loopPalette p hp m (k + j) ≤ (12 * p) ^ 6 := by
  intro j
  induction j with
  | zero => exact hle
  | succ j ih =>
    rw [← Nat.add_assoc]
    have hnot : ¬ (12 * p) ^ 6 < loopPalette p hp m (k + j) := Nat.not_lt.2 ih
    simp only [loopPalette, hnot, ↓reduceDIte]
    exact ih

/-- Tower convergence: after at most `2 * Nat.logStar m + 3` loop steps,
`loopPalette p hp m s ≤ (12 * p) ^ 6`. -/
private theorem loopPalette_converges (p : ℕ) (hp : 1 ≤ p) (m : ℕ) :
    loopPalette p hp m (2 * Nat.logStar m + 3) ≤ (12 * p) ^ 6 := by
  -- Prove by induction on `t`: if `loopPalette ... k ≤ twoTower (t + 5)`, then
  -- `loopPalette ... (k + 2 * t + 3) ≤ (12 * p) ^ 6`.
  suffices h : ∀ t k, loopPalette p hp m k ≤ Nat.twoTower (t + 5) →
      loopPalette p hp m (k + 2 * t + 3) ≤ (12 * p) ^ 6 by
    have hm_le : loopPalette p hp m 0 ≤ Nat.twoTower (Nat.logStar m + 5) := by
      change m ≤ Nat.twoTower (Nat.logStar m + 5)
      exact (Nat.le_twoTower_logStar m).trans (Nat.twoTower_monotone (by omega))
    simpa using h (Nat.logStar m) 0 hm_le
  intro t
  induction t with
  | zero =>
    intro k hk
    by_cases h0 : (12 * p) ^ 6 < loopPalette p hp m k
    · by_cases hb0 : (12 * p) ^ 2 ≤ Nat.clog 2 (loopPalette p hp m k)
      · have h1_cl := clog_loopPalette_step_le hp h0 hb0
        have hL0 : Nat.clog 2 (loopPalette p hp m k) ≤ 2 ^ 16 := by
          have htw4 : Nat.twoTower 4 = 2 ^ 16 := by
            simp [Nat.twoTower_succ, Nat.twoTower_zero]
          have htw5 : Nat.twoTower 5 = 2 ^ (2 ^ 16) := by
            rw [show (5 : ℕ) = 4 + 1 by rfl, Nat.twoTower_succ, htw4]
          exact Nat.clog_le_of_le_pow (hk.trans htw5.le)
        have hL1 : Nat.clog 2 (loopPalette p hp m (k + 1)) ≤ 64 := by
          have hcl0 : Nat.clog 2 (Nat.clog 2 (loopPalette p hp m k)) ≤ 16 :=
            Nat.clog_le_of_le_pow hL0
          omega
        by_cases h1 : (12 * p) ^ 6 < loopPalette p hp m (k + 1)
        · have h144 : 144 ≤ (12 * p) ^ 2 := by
            calc 144 = 12 ^ 2 := by norm_num
              _ ≤ (12 * p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h2 := loopPalette_caseB_le hp h1 (by omega)
          simpa [Nat.add_assoc] using loopPalette_stable hp h2 1
        · simpa [Nat.add_assoc] using loopPalette_stable hp (Nat.le_of_not_lt h1) 2
      · have h1 := loopPalette_caseB_le hp h0 (Nat.lt_of_not_ge hb0)
        simpa [Nat.add_assoc] using loopPalette_stable hp h1 2
    · simpa [Nat.add_assoc] using loopPalette_stable hp (Nat.le_of_not_lt h0) 3
  | succ t ih =>
    intro k hk
    by_cases h0 : (12 * p) ^ 6 < loopPalette p hp m k
    · by_cases hb0 : (12 * p) ^ 2 ≤ Nat.clog 2 (loopPalette p hp m k)
      · have h1_cl := clog_loopPalette_step_le hp h0 hb0
        by_cases h1 : (12 * p) ^ 6 < loopPalette p hp m (k + 1)
        · by_cases hb1 : (12 * p) ^ 2 ≤ Nat.clog 2 (loopPalette p hp m (k + 1))
          · have h2_cl := clog_loopPalette_step_le hp h1 hb1
            -- Show `loopPalette ... (k + 2) ≤ twoTower (t + 5)`
            have hL0 : Nat.clog 2 (loopPalette p hp m k) ≤ Nat.twoTower (t + 5) := by
              rw [show t + 1 + 5 = (t + 5) + 1 by omega, Nat.twoTower_succ] at hk
              exact Nat.clog_le_of_le_pow hk
            have hclL0 : Nat.clog 2 (Nat.clog 2 (loopPalette p hp m k)) ≤ Nat.twoTower (t + 4) := by
              rw [show t + 5 = (t + 4) + 1 by omega, Nat.twoTower_succ] at hL0
              exact Nat.clog_le_of_le_pow hL0
            have hL1 : Nat.clog 2 (loopPalette p hp m (k + 1)) ≤ 4 * Nat.twoTower (t + 4) :=
              h1_cl.trans (Nat.mul_le_mul_left 4 hclL0)
            have hclL1 : Nat.clog 2 (Nat.clog 2 (loopPalette p hp m (k + 1))) ≤
                2 + Nat.twoTower (t + 3) := by
              have hpow : 4 * Nat.twoTower (t + 4) ≤ 2 ^ (2 + Nat.twoTower (t + 3)) := by
                rw [pow_add, show t + 4 = (t + 3) + 1 by omega, Nat.twoTower_succ]
                norm_num
              exact Nat.clog_le_of_le_pow (hL1.trans hpow)
            have htw3_ge16 : 16 ≤ Nat.twoTower (t + 3) := by
              have : Nat.twoTower 3 = 16 := by simp [Nat.twoTower_succ, Nat.twoTower_zero]
              exact this ▸ Nat.twoTower_monotone (by omega : 3 ≤ t + 3)
            have hL2 : Nat.clog 2 (loopPalette p hp m (k + 2)) ≤ Nat.twoTower (t + 4) := by
              have htw4 : Nat.twoTower (t + 4) = 2 ^ Nat.twoTower (t + 3) := by
                rw [show t + 4 = (t + 3) + 1 by omega, Nat.twoTower_succ]
              have h8 := eight_mul_le_two_pow (by omega : 6 ≤ Nat.twoTower (t + 3))
              have h4 : 4 * (2 + Nat.twoTower (t + 3)) ≤ 2 ^ Nat.twoTower (t + 3) := by omega
              exact (h2_cl.trans (Nat.mul_le_mul_left 4 hclL1)).trans (htw4.symm ▸ h4)
            have hk2 : loopPalette p hp m (k + 2) ≤ Nat.twoTower (t + 5) := by
              rw [show t + 5 = (t + 4) + 1 by omega, Nat.twoTower_succ]
              exact (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) hL2)
            simpa [show k + 2 * (t + 1) + 3 = (k + 2) + 2 * t + 3 by omega] using ih (k + 2) hk2
          · have h2 := loopPalette_caseB_le hp h1 (Nat.lt_of_not_ge hb1)
            simpa [show k + 2 * (t + 1) + 3 = (k + 2) + (2 * t + 3) by omega] using
              loopPalette_stable hp h2 (2 * t + 3)
        · simpa [show k + 2 * (t + 1) + 3 = (k + 1) + (2 * t + 4) by omega] using
            loopPalette_stable hp (Nat.le_of_not_lt h1) (2 * t + 4)
      · have h1 := loopPalette_caseB_le hp h0 (Nat.lt_of_not_ge hb0)
        simpa [show k + 2 * (t + 1) + 3 = (k + 1) + (2 * t + 4) by omega] using
          loopPalette_stable hp h1 (2 * t + 4)
    · simpa [show k + 2 * (t + 1) + 3 = k + (2 * (t + 1) + 3) by omega] using
        loopPalette_stable hp (Nat.le_of_not_lt h0) (2 * (t + 1) + 3)

/-! ### Full Iterated Defective Coloring Protocol -/

/-- Round-indexed polynomial reduction step function keeping the local state type `ℕ` uniform
across all `2 * Nat.logStar m + 4` rounds. -/
private noncomputable def defectiveStep (p : ℕ) (hp : 1 ≤ p) (m S : ℕ) (step own : ℕ)
    (ms : Multiset ℕ) : ℕ :=
  if _ : step < S then
    let cur := loopPalette p hp m step
    if hcur : (12 * p) ^ 6 < cur then
      have hcur2 : 2 ≤ cur := (two_le_twelve_mul_pow6 hp).trans hcur.le
      have hq_pos : 0 < loopPrime p cur hp hcur2 := (bertrandPrime_prime _).pos
      polyStep (loopPrime p cur hp hcur2) (loopDeg p cur hp hcur2) hq_pos own ms
    else own
  else if step = S then
    have hq_pos : 0 < bertrandPrime (12 * p) (by omega) := (bertrandPrime_prime _).pos
    polyStep (bertrandPrime (12 * p) (by omega)) 5 hq_pos own ms
  else own

/-- Number of clock (and awake) rounds of `defectiveColoringProtocol p hp C`:
`2 * Nat.logStar C + 4`. -/
abbrev defectiveColoringRounds (C : ℕ) : ℕ :=
  2 * Nat.logStar C + 4

/-- Exact round count of `defectiveColoringProtocol`: `2 * Nat.logStar C + 4`. -/
theorem defectiveColoringRounds_eq (C : ℕ) :
    defectiveColoringRounds C = 2 * Nat.logStar C + 4 := by
  rfl

/-- Deterministic `O(log* C)`-round sleeping protocol computing a `(Δ / p)`-defective
`576 * p²`-coloring from any initial proper `C`-coloring (`arXiv:2112.05344`, Section 3.3,
after Barenboim–Elkin [BEbook13]). -/
noncomputable def defectiveColoringProtocol (p : ℕ) (hp : 1 ≤ p) (C : ℕ) :
    SleepingProtocol ℕ ℕ ℕ ℕ :=
  SleepingProtocol.ofBroadcast
    (Cslib.Distributed.LocalGraph.BroadcastProtocol.fullInfo id
      (defectiveStep p hp C (2 * Nat.logStar C + 3)) id)

/-- Defect accumulated after `k` steps of `defectiveStep` on a graph of max degree `≤ Δ`. -/
private noncomputable def loopDefectBound (p : ℕ) (hp : 1 ≤ p) (m Δ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let cur := loopPalette p hp m k
    if hcur : (12 * p) ^ 6 < cur then
      have hcur2 : 2 ≤ cur := (two_le_twelve_mul_pow6 hp).trans hcur.le
      loopDefectBound p hp m Δ k + (loopDeg p cur hp hcur2 * Δ) / loopPrime p cur hp hcur2
    else loopDefectBound p hp m Δ k

private theorem fullInfo_ofBroadcast_run_zero {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (step : ℕ → ℕ → Multiset ℕ → ℕ) (x : V → ℕ) :
    (SleepingProtocol.ofBroadcast
      (Cslib.Distributed.LocalGraph.BroadcastProtocol.fullInfo id step id)).run G x 0 = x := by
  funext u
  rw [SleepingProtocol.ofBroadcast_run]
  rfl

private theorem fullInfo_ofBroadcast_run_succ {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (step : ℕ → ℕ → Multiset ℕ → ℕ) (x : V → ℕ) (k : ℕ) (u : V) :
    (SleepingProtocol.ofBroadcast
      (Cslib.Distributed.LocalGraph.BroadcastProtocol.fullInfo id step id)).run G x (k + 1) u =
    step k
      ((SleepingProtocol.ofBroadcast
        (Cslib.Distributed.LocalGraph.BroadcastProtocol.fullInfo id step id)).run G x k u)
      ((G.neighborFinset u).val.map
        ((SleepingProtocol.ofBroadcast
          (Cslib.Distributed.LocalGraph.BroadcastProtocol.fullInfo id step id)).run G x k)) := by
  simp only [SleepingProtocol.ofBroadcast_run]
  rfl

private theorem defectiveColoring_loop_inv {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {p C Δ : ℕ} (hp : 1 ≤ p) (hdeg : ∀ u, G.degree u ≤ Δ)
    {x : V → ℕ} (hx_prop : ∀ u v, G.Adj u v → x u ≠ x v) (hx_lt : ∀ u, x u < C) :
    ∀ k ≤ 2 * Nat.logStar C + 3,
      IsDefectiveColoring G (loopDefectBound p hp C Δ k) (loopPalette p hp C k)
        ((defectiveColoringProtocol p hp C).run G x k) := by
  intro k hk
  induction k with
  | zero =>
    rw [loopDefectBound, loopPalette, isDefectiveColoring_zero_iff]
    rw [defectiveColoringProtocol, fullInfo_ofBroadcast_run_zero]
    exact ⟨hx_lt, hx_prop⟩
  | succ k ih =>
    have ihk := ih (by omega)
    set cur := loopPalette p hp C k
    have hstep_run : ∀ u, (defectiveColoringProtocol p hp C).run G x (k + 1) u =
        defectiveStep p hp C (2 * Nat.logStar C + 3) k
          ((defectiveColoringProtocol p hp C).run G x k u)
          ((G.neighborFinset u).val.map ((defectiveColoringProtocol p hp C).run G x k)) :=
      fun u ↦ fullInfo_ofBroadcast_run_succ G _ x k u
    have hk_lt : k < 2 * Nat.logStar C + 3 := by omega
    by_cases hcur : (12 * p) ^ 6 < cur
    · have hcur2 : 2 ≤ cur := (two_le_twelve_mul_pow6 hp).trans hcur.le
      set q := loopPrime p cur hp hcur2
      set r := loopDeg p cur hp hcur2
      have hq_prime : q.Prime := bertrandPrime_prime _
      have hcur_le : cur ≤ q ^ (r + 1) := le_pow_div_log_add_one hq_prime.two_le
      have ihk' : IsDefectiveColoring G (loopDefectBound p hp C Δ k) (q ^ (r + 1))
          ((defectiveColoringProtocol p hp C).run G x k) :=
        ⟨fun u ↦ lt_of_lt_of_le (ihk.1 u) hcur_le, ihk.2⟩
      have hpoly := polyStepProtocol_run G hq_prime hdeg ihk'
      have heq_fn : (defectiveColoringProtocol p hp C).run G x (k + 1) =
          (polyStepProtocol q r hq_prime.pos).run G
            ((defectiveColoringProtocol p hp C).run G x k) 1 := by
        funext u
        rw [hstep_run u, polyStepProtocol, fullInfo_ofBroadcast_run_succ,
          fullInfo_ofBroadcast_run_zero]
        dsimp only [defectiveStep]
        split_ifs
        rfl
      rw [heq_fn]
      have hcur' : (12 * p) ^ 6 < loopPalette p hp C k := hcur
      simp only [loopDefectBound, loopPalette, hcur', ↓reduceDIte]
      exact hpoly
    · have heq_fn : (defectiveColoringProtocol p hp C).run G x (k + 1) =
          (defectiveColoringProtocol p hp C).run G x k := by
        funext u
        rw [hstep_run u]
        dsimp only [defectiveStep]
        split_ifs
        rfl
      rw [heq_fn]
      have hcur' : ¬ (12 * p) ^ 6 < loopPalette p hp C k := hcur
      simp only [loopDefectBound, loopPalette, hcur', ↓reduceDIte]
      exact ihk

/-- Single-step defect bound: `(loopDeg * Δ) / loopPrime ≤ Δ / (4 * p * Nat.log 2 loopPrime)`. -/
private theorem loopStep_defect_le {p cur Δ : ℕ} (hp : 1 ≤ p) (hcur2 : 2 ≤ cur) :
    4 * p * Nat.log 2 (loopPrime p cur hp hcur2) *
      ((loopDeg p cur hp hcur2 * Δ) / loopPrime p cur hp hcur2) ≤ Δ := by
  set L := Nat.clog 2 cur
  set q := loopPrime p cur hp hcur2
  set b := Nat.log 2 q
  set r := loopDeg p cur hp hcur2
  have hL_pos : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
  have hq_gt : 4 * p * L < q := lt_bertrandPrime _
  have hrb : b * r ≤ L := Nat.mul_div_le L b
  have h1 : q * ((r * Δ) / q) ≤ r * Δ := Nat.mul_div_le (r * Δ) q
  have h2 : (4 * p * L) * ((r * Δ) / q) ≤ r * Δ :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hq_gt)).trans h1
  have h3 : (4 * p * b * ((r * Δ) / q)) * L ≤ Δ * L := by
    calc (4 * p * b * ((r * Δ) / q)) * L
        = b * ((4 * p * L) * ((r * Δ) / q)) := by ring
      _ ≤ b * (r * Δ) := Nat.mul_le_mul_left b h2
      _ = (b * r) * Δ := by ring
      _ ≤ L * Δ := Nat.mul_le_mul_right Δ hrb
      _ = Δ * L := mul_comm L Δ
  exact Nat.le_of_mul_le_mul_right h3 hL_pos

/-- Backwards tower lower bound on `Nat.clog 2 (loopPalette ...)` across consecutive Case-A steps:
if all steps `i ∈ [0, s)` satisfy `144 ≤ L_i` and `(12 * p)^2 ≤ L_i` and `(12 * p)^6 < cur_i`,
then `2 ^ (7 * 2 ^ j) ≤ L_{s - 1 - j}` for all `j < s`. -/
private theorem caseA_clog_ge_pow {p C s : ℕ} (hp : 1 ≤ p)
    (hA : ∀ i < s, (12 * p) ^ 6 < loopPalette p hp C i ∧
      (12 * p) ^ 2 ≤ Nat.clog 2 (loopPalette p hp C i)) :
    ∀ j < s, 2 ^ (7 * 2 ^ j) ≤ Nat.clog 2 (loopPalette p hp C (s - 1 - j)) := by
  intro j
  induction j with
  | zero =>
    intro hs
    have hlast := (hA (s - 1) (by omega)).2
    have h144 : 144 ≤ (12 * p) ^ 2 := by
      calc 144 = 12 ^ 2 := by norm_num
        _ ≤ (12 * p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h128 : 2 ^ (7 * 2 ^ 0) = 128 := by norm_num
    simp only [Nat.sub_zero]
    rw [h128]
    omega
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    set i := s - 1 - (j + 1)
    have hi_lt : i < s := by omega
    have hi1 : i + 1 = s - 1 - j := by omega
    have hstep := clog_loopPalette_step_le hp (hA i hi_lt).1 (hA i hi_lt).2
    rw [hi1] at hstep
    have hcl_ge : 2 ^ (7 * 2 ^ j - 2) ≤ Nat.clog 2 (Nat.clog 2 (loopPalette p hp C i)) := by
      have hmul : 4 * 2 ^ (7 * 2 ^ j - 2) = 2 ^ (7 * 2 ^ j) := by
        have h7 : 2 ≤ 7 * 2 ^ j := by
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
          omega
        have hsplit : 7 * 2 ^ j = (7 * 2 ^ j - 2) + 2 := by omega
        conv_rhs => rw [hsplit, pow_add]
        ring
      rw [← hmul] at ihj
      omega
    have hlog_ge : 2 ^ (7 * 2 ^ j - 2) - 1 ≤ Nat.log 2 (Nat.clog 2 (loopPalette p hp C i)) := by
      have hcl_le : Nat.clog 2 (Nat.clog 2 (loopPalette p hp C i)) ≤
          Nat.log 2 (Nat.clog 2 (loopPalette p hp C i)) + 1 :=
        Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) _))
      omega
    have h5 : 5 * 2 ^ j ≤ 7 * 2 ^ j - 2 := by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      omega
    have h14 : 7 * 2 ^ (j + 1) ≤ 2 ^ (7 * 2 ^ j - 2) - 1 := by
      have h1 := fourteen_mul_le_two_pow_five_mul_sub_one (k := 2 ^ j)
        (Nat.one_le_pow j 2 (by omega))
      have h2 : 2 ^ (5 * 2 ^ j) ≤ 2 ^ (7 * 2 ^ j - 2) := Nat.pow_le_pow_right (by omega) h5
      rw [pow_succ]
      omega
    have hlog_ge2 : 7 * 2 ^ (j + 1) ≤ Nat.log 2 (Nat.clog 2 (loopPalette p hp C i)) :=
      le_trans h14 hlog_ge
    have hLi_pos : Nat.clog 2 (loopPalette p hp C i) ≠ 0 := by
      have h2 := (hA i hi_lt).2
      have h1 : 1 ≤ (12 * p) ^ 2 := Nat.one_le_pow 2 (12 * p) (by omega)
      omega
    exact (Nat.pow_le_pow_right (by omega) hlog_ge2).trans (Nat.pow_log_le_self 2 hLi_pos)

/-- Total defect accumulated by all Case-A steps plus at most one Case-B step is at most
`(19 * Δ) / (168 * p)` (expressed fraction-free as `168 * p * d ≤ 19 * Δ`). -/
private theorem loopDefectBound_le (p : ℕ) (hp : 1 ≤ p) (C Δ k : ℕ) :
    168 * p * loopDefectBound p hp C Δ k ≤ 19 * Δ := by
  classical
  have hex : ∃ s ≤ k,
      (∀ i < s, (12 * p) ^ 6 < loopPalette p hp C i ∧
        (12 * p) ^ 2 ≤ Nat.clog 2 (loopPalette p hp C i)) ∧
      (s = k ∨ ¬ ((12 * p) ^ 6 < loopPalette p hp C s ∧
        (12 * p) ^ 2 ≤ Nat.clog 2 (loopPalette p hp C s))) := by
    by_cases hall : ∀ i < k, (12 * p) ^ 6 < loopPalette p hp C i ∧
        (12 * p) ^ 2 ≤ Nat.clog 2 (loopPalette p hp C i)
    · exact ⟨k, le_rfl, hall, Or.inl rfl⟩
    · push Not at hall
      let s := Nat.find hall
      have hs_spec := Nat.find_spec hall
      refine ⟨s, Nat.le_of_lt hs_spec.1, fun i hi ↦ ?_, Or.inr ?_⟩
      · by_contra hnot
        have : s ≤ i := Nat.find_min' hall
          ⟨lt_trans hi hs_spec.1, fun h1 ↦ Nat.lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩⟩
        omega
      · intro hboth
        exact Nat.not_lt.2 hboth.2 (hs_spec.2 hboth.1)
  obtain ⟨s, hs_le, hA, hs_end⟩ := hex
  have hA_bound : 14 * p * loopDefectBound p hp C Δ s ≤ Δ := by
    have hgeom : ∀ m ≤ s,
        2 ^ (s - 1) * (28 * p * loopDefectBound p hp C Δ m) ≤
          (∑ i ∈ Finset.range m, 2 ^ i) * Δ := by
      intro m hm
      induction m with
      | zero => simp [loopDefectBound]
      | succ m ihm =>
        have ihm' := ihm (by omega)
        have hAm := hA m (by omega)
        have hcur2 : 2 ≤ loopPalette p hp C m := (two_le_twelve_mul_pow6 hp).trans hAm.1.le
        have hdef_succ : loopDefectBound p hp C Δ (m + 1) =
            loopDefectBound p hp C Δ m +
              (loopDeg p (loopPalette p hp C m) hp hcur2 * Δ) /
                loopPrime p (loopPalette p hp C m) hp hcur2 := by
          simp only [loopDefectBound, hAm.1, ↓reduceDIte]
        rw [hdef_succ, mul_add, mul_add, Finset.sum_range_succ, add_mul]
        refine Nat.add_le_add ihm' ?_
        set j := s - 1 - m
        have hj_lt : j < s := by omega
        have hj_idx : s - 1 - j = m := by omega
        have hLm : 2 ^ (7 * 2 ^ j) ≤ Nat.clog 2 (loopPalette p hp C m) :=
          hj_idx ▸ caseA_clog_ge_pow hp hA j hj_lt
        have hqm : 2 ^ (7 * 2 ^ j) ≤ loopPrime p (loopPalette p hp C m) hp hcur2 := by
          have hgt : 4 * p * Nat.clog 2 (loopPalette p hp C m) <
              loopPrime p (loopPalette p hp C m) hp hcur2 := lt_bertrandPrime _
          have : Nat.clog 2 (loopPalette p hp C m) ≤
              4 * p * Nat.clog 2 (loopPalette p hp C m) := by nlinarith
          omega
        have hlog_ge : 7 * 2 ^ j ≤ Nat.log 2 (loopPrime p (loopPalette p hp C m) hp hcur2) :=
          Nat.le_log_of_pow_le (by omega) hqm
        have hstep := loopStep_defect_le (Δ := Δ) hp hcur2
        have h28 : 28 * p * 2 ^ j *
            ((loopDeg p (loopPalette p hp C m) hp hcur2 * Δ) /
              loopPrime p (loopPalette p hp C m) hp hcur2) ≤ Δ := by
          have hle1 : 28 * p * 2 ^ j ≤
              4 * p * Nat.log 2 (loopPrime p (loopPalette p hp C m) hp hcur2) := by
            have : 28 * p * 2 ^ j = 4 * p * (7 * 2 ^ j) := by ring
            rw [this]
            exact Nat.mul_le_mul_left (4 * p) hlog_ge
          exact (Nat.mul_le_mul_right _ hle1).trans hstep
        have hpow_eq : 2 ^ (s - 1) = 2 ^ m * 2 ^ j := by
          rw [← pow_add]
          congr 1
          omega
        calc 2 ^ (s - 1) * (28 * p *
              ((loopDeg p (loopPalette p hp C m) hp hcur2 * Δ) /
                loopPrime p (loopPalette p hp C m) hp hcur2))
            = 2 ^ m * (28 * p * 2 ^ j *
              ((loopDeg p (loopPalette p hp C m) hp hcur2 * Δ) /
                loopPrime p (loopPalette p hp C m) hp hcur2)) := by rw [hpow_eq]; ring
          _ ≤ 2 ^ m * Δ := Nat.mul_le_mul_left (2 ^ m) h28
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp [loopDefectBound]
    · have hsum_lt : ∑ i ∈ Finset.range s, 2 ^ i < 2 ^ s := by
        have hgeom_sum : ∀ t, ∑ i ∈ Finset.range t, 2 ^ i + 1 = 2 ^ t := fun t ↦ by
          induction t with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, pow_succ, mul_two]
            omega
        have := hgeom_sum s
        omega
      have htot := hgeom s le_rfl
      have h2s : 2 ^ s = 2 ^ (s - 1) * 2 := by
        have : s = (s - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      have hmul_le : 2 ^ (s - 1) * (28 * p * loopDefectBound p hp C Δ s) ≤
          2 ^ (s - 1) * (2 * Δ) := by
        calc _ ≤ (∑ i ∈ Finset.range s, 2 ^ i) * Δ := htot
          _ ≤ 2 ^ s * Δ := Nat.mul_le_mul_right Δ (Nat.le_of_lt hsum_lt)
          _ = 2 ^ (s - 1) * (2 * Δ) := by rw [h2s]; ring
      have hcancel := Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by omega : 0 < 2))
      have h2eq : 2 * (14 * p * loopDefectBound p hp C Δ s) ≤ 2 * Δ := by linarith
      omega
  rcases hs_end with rfl | hfail
  · have h12 : 168 * p * loopDefectBound p hp C Δ s =
        12 * (14 * p * loopDefectBound p hp C Δ s) := by ring
    linarith
  · have hstep_s_le : 24 * p * (loopDefectBound p hp C Δ k - loopDefectBound p hp C Δ s) ≤ Δ ∧
        loopDefectBound p hp C Δ s ≤ loopDefectBound p hp C Δ k := by
      have hconst : ∀ m, loopPalette p hp C m ≤ (12 * p) ^ 6 →
          ∀ t, loopDefectBound p hp C Δ (m + t) = loopDefectBound p hp C Δ m := by
        intro m hm t
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [← Nat.add_assoc]
          have hst := loopPalette_stable hp hm t
          have hnot : ¬ (12 * p) ^ 6 < loopPalette p hp C (m + t) := Nat.not_lt.2 hst
          simp only [loopDefectBound, hnot, ↓reduceDIte]
          exact iht
      by_cases hcur_s : (12 * p) ^ 6 < loopPalette p hp C s
      · have hsmall_s : Nat.clog 2 (loopPalette p hp C s) < (12 * p) ^ 2 := by
          by_contra hge
          exact hfail ⟨hcur_s, Nat.le_of_not_lt hge⟩
        rcases eq_or_lt_of_le hs_le with rfl | hs_lt
        · exact ⟨by simp, le_rfl⟩
        · have hpal_s1 : loopPalette p hp C (s + 1) ≤ (12 * p) ^ 6 :=
            loopPalette_caseB_le hp hcur_s hsmall_s
          have heq_k : loopDefectBound p hp C Δ k = loopDefectBound p hp C Δ (s + 1) := by
            have hk_eq : k = (s + 1) + (k - (s + 1)) := by omega
            rw [hk_eq]
            exact hconst (s + 1) hpal_s1 (k - (s + 1))
          have hcur2 : 2 ≤ loopPalette p hp C s := (two_le_twelve_mul_pow6 hp).trans hcur_s.le
          have hdef_s1 : loopDefectBound p hp C Δ (s + 1) =
              loopDefectBound p hp C Δ s +
                (loopDeg p (loopPalette p hp C s) hp hcur2 * Δ) /
                  loopPrime p (loopPalette p hp C s) hp hcur2 := by
            simp only [loopDefectBound, hcur_s, ↓reduceDIte]
          have hL_ge : 21 ≤ Nat.clog 2 (loopPalette p hp C s) := by
            have h6 : 2 ^ 21 ≤ (12 * p) ^ 6 := by
              calc 2 ^ 21 = 2097152 := by norm_num
                _ ≤ 12 ^ 6 := by norm_num
                _ ≤ (12 * p) ^ 6 := Nat.pow_le_pow_left (by omega) 6
            have hlt21 : 2 ^ 21 < loopPalette p hp C s := lt_of_le_of_lt h6 hcur_s
            have hle_cl := Nat.le_pow_clog (by omega : 1 < 2) (loopPalette p hp C s)
            by_contra hlt'
            have : 2 ^ Nat.clog 2 (loopPalette p hp C s) ≤ 2 ^ 21 :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hq_ge : 64 ≤ loopPrime p (loopPalette p hp C s) hp hcur2 := by
            have hgt : 4 * p * Nat.clog 2 (loopPalette p hp C s) <
                loopPrime p (loopPalette p hp C s) hp hcur2 := lt_bertrandPrime _
            have h84 : 84 ≤ 4 * p * Nat.clog 2 (loopPalette p hp C s) := by nlinarith
            omega
          have hlog_ge6 : 6 ≤ Nat.log 2 (loopPrime p (loopPalette p hp C s) hp hcur2) :=
            Nat.le_log_of_pow_le (by omega) (by norm_num; exact hq_ge)
          have hstep_b := loopStep_defect_le (Δ := Δ) hp hcur2
          have h24 : 24 * p * ((loopDeg p (loopPalette p hp C s) hp hcur2 * Δ) /
              loopPrime p (loopPalette p hp C s) hp hcur2) ≤ Δ := by
            have hle24 : 24 * p ≤ 4 * p *
                Nat.log 2 (loopPrime p (loopPalette p hp C s) hp hcur2) := by
              have : 24 * p = 4 * p * 6 := by ring
              rw [this]
              exact Nat.mul_le_mul_left (4 * p) hlog_ge6
            exact (Nat.mul_le_mul_right _ hle24).trans hstep_b
          rw [heq_k, hdef_s1, Nat.add_sub_cancel_left]
          exact ⟨h24, Nat.le_add_right _ _⟩
      · have heq_k : loopDefectBound p hp C Δ k = loopDefectBound p hp C Δ s := by
          have hk_eq : k = s + (k - s) := by omega
          rw [hk_eq]
          exact hconst s (Nat.le_of_not_lt hcur_s) (k - s)
        rw [heq_k, Nat.sub_self]
        exact ⟨by simp, le_rfl⟩
    obtain ⟨hB_bound, hle_sk⟩ := hstep_s_le
    have hsplit_eq : loopDefectBound p hp C Δ k =
        loopDefectBound p hp C Δ s + (loopDefectBound p hp C Δ k - loopDefectBound p hp C Δ s) :=
      (Nat.add_sub_of_le hle_sk).symm
    calc 168 * p * loopDefectBound p hp C Δ k
        = 12 * (14 * p * loopDefectBound p hp C Δ s) +
          7 * (24 * p * (loopDefectBound p hp C Δ k - loopDefectBound p hp C Δ s)) := by
            conv_lhs => rw [hsplit_eq]
            ring
      _ ≤ 12 * Δ + 7 * Δ := Nat.add_le_add (Nat.mul_le_mul_left 12 hA_bound)
          (Nat.mul_le_mul_left 7 hB_bound)
      _ = 19 * Δ := by ring

/-- **Barenboim–Elkin Defective Coloring** (`arXiv:2112.05344`, Section 3.3, Algorithm 1 line 2,
after [BEbook13]): for any `p ≥ 1`, from any proper `C`-coloring `x` (such as unique vertex IDs
`< C`) on a graph `G` with maximum degree `≤ Δ`, `defectiveColoringProtocol p hp C` computes a
`(Δ / p)`-defective `(576 * p ^ 2)`-coloring in `defectiveColoringRounds C = 2 * Nat.logStar C + 4`
clock and awake rounds. -/
theorem defectiveColoring_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {p C Δ : ℕ} (hp : 1 ≤ p) (hdeg : ∀ u, G.degree u ≤ Δ)
    {x : V → ℕ} (hx_prop : ∀ u v, G.Adj u v → x u ≠ x v) (hx_lt : ∀ u, x u < C) :
    IsDefectiveColoring G (Δ / p) (576 * p ^ 2)
      ((defectiveColoringProtocol p hp C).run G x (defectiveColoringRounds C)) ∧
    (defectiveColoringProtocol p hp C).awakeComplexity G x (defectiveColoringRounds C) ≤
      defectiveColoringRounds C := by
  refine ⟨?_, (defectiveColoringProtocol p hp C).awakeComplexity_le_clock G x _⟩
  set S := 2 * Nat.logStar C + 3
  have hloop := defectiveColoring_loop_inv G hp hdeg hx_prop hx_lt S le_rfl
  have hconv : loopPalette p hp C S ≤ (12 * p) ^ 6 := loopPalette_converges p hp C
  set qFin := bertrandPrime (12 * p) (by omega)
  have hqFin_prime : qFin.Prime := bertrandPrime_prime _
  have hqFin_gt : 12 * p < qFin := lt_bertrandPrime _
  have hqFin_le : qFin ≤ 24 * p := by
    have := bertrandPrime_le (n := 12 * p) (by omega)
    omega
  have hcap : loopPalette p hp C S ≤ qFin ^ (5 + 1) :=
    hconv.trans (Nat.pow_le_pow_left (Nat.le_of_lt hqFin_gt) 6)
  have hloop' : IsDefectiveColoring G (loopDefectBound p hp C Δ S) (qFin ^ (5 + 1))
      ((defectiveColoringProtocol p hp C).run G x S) :=
    ⟨fun u ↦ lt_of_lt_of_le (hloop.1 u) hcap, hloop.2⟩
  have hfin := polyStepProtocol_run G hqFin_prime hdeg hloop'
  have hrun_eq : (defectiveColoringProtocol p hp C).run G x (defectiveColoringRounds C) =
      (polyStepProtocol qFin 5 hqFin_prime.pos).run G
        ((defectiveColoringProtocol p hp C).run G x S) 1 := by
    funext u
    have hR : defectiveColoringRounds C = S + 1 := rfl
    conv_lhs => rw [hR, defectiveColoringProtocol, fullInfo_ofBroadcast_run_succ]
    conv_rhs => rw [polyStepProtocol, fullInfo_ofBroadcast_run_succ, fullInfo_ofBroadcast_run_zero]
    simp only [defectiveStep, S, lt_irrefl, ↓reduceDIte, ↓reduceIte]
    rfl
  rw [hrun_eq]
  have hq2_le : qFin ^ 2 ≤ 576 * p ^ 2 := by nlinarith
  have hdef_le : loopDefectBound p hp C Δ S + (5 * Δ) / qFin ≤ Δ / p := by
    have h1 := loopDefectBound_le p hp C Δ S
    have h2 : 12 * p * ((5 * Δ) / qFin) ≤ 5 * Δ :=
      (Nat.mul_le_mul_right _ (Nat.le_of_lt hqFin_gt)).trans (Nat.mul_div_le (5 * Δ) qFin)
    have hp_mul : p * (loopDefectBound p hp C Δ S + (5 * Δ) / qFin) ≤ Δ :=
      Nat.le_of_mul_le_mul_left (by nlinarith : 168 * (p * _) ≤ 168 * Δ) (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  exact ⟨fun u ↦ lt_of_lt_of_le (hfin.1 u) hq2_le, fun u ↦ (hfin.2 u).trans hdef_le⟩

/-! ### Linial's `O(Δ²)`-Proper-Coloring as Specialization `p = Δ + 1` -/

/-- **Linial's `O(Δ²)`-vertex-coloring protocol** (`arXiv:2112.05344`, §§3–5, after [L86]):
specialization of `defectiveColoringProtocol` to `p = Δ + 1`. -/
noncomputable def linialColoringProtocol (Δ C : ℕ) : SleepingProtocol ℕ ℕ ℕ ℕ :=
  defectiveColoringProtocol (Δ + 1) (Nat.succ_pos Δ) C

/-- **Linial's `O(Δ²)`-Vertex-Coloring Theorem**: on any finite graph `G` of maximum degree `≤ Δ`,
from any initial proper `C`-coloring `x` (in particular unique vertex IDs `< C`),
`linialColoringProtocol Δ C` computes a proper `576 * (Δ + 1)²`-coloring in
`defectiveColoringRounds C = 2 * Nat.logStar C + 4` clock and awake rounds. -/
theorem linialColoring_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {Δ C : ℕ} (hdeg : ∀ u, G.degree u ≤ Δ)
    {x : V → ℕ} (hx_prop : ∀ u v, G.Adj u v → x u ≠ x v) (hx_lt : ∀ u, x u < C) :
    (∀ u v, G.Adj u v →
      (linialColoringProtocol Δ C).run G x (defectiveColoringRounds C) u ≠
      (linialColoringProtocol Δ C).run G x (defectiveColoringRounds C) v) ∧
    (∀ u, (linialColoringProtocol Δ C).run G x (defectiveColoringRounds C) u <
      576 * (Δ + 1) ^ 2) ∧
    (linialColoringProtocol Δ C).awakeComplexity G x (defectiveColoringRounds C) ≤
      defectiveColoringRounds C := by
  have h := defectiveColoring_spec G (p := Δ + 1) (Nat.succ_pos Δ) hdeg hx_prop hx_lt
  have hzero : Δ / (Δ + 1) = 0 := Nat.div_eq_of_lt (Nat.lt_succ_self Δ)
  rw [hzero, isDefectiveColoring_zero_iff] at h
  exact ⟨h.1.2, h.1.1, h.2⟩

end Papers.arxiv_2112_05344
