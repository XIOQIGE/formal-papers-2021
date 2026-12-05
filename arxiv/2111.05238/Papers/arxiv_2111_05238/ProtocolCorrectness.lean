module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Kumaraswamy, Srinivas Vivek,
   "Cryptanalysis of the Privacy-Preserving Ride-Hailing Service TRACE", arXiv:2111.05238,
   https://arxiv.org/abs/2111.05238, DOI: https://doi.org/10.1007/978-3-030-92518-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05238.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# TRACE Protocol Correctness and Countermeasure Remarks

Formal proofs of Step 3 quadrant-membership correctness, Step 7 circle-range query
correctness, the Section 3.1 remark that fresh masks `a_{ijh}` preserve Step 3
correctness, and the Section 3.2 remark that independent masks `r_{ij1} ≠ r_{ij2}`
violate Step 3 correctness (`arXiv:2111.05238`, Sections 2.3, 3.1, and 3.2).

## Main definitions

* `Papers.arxiv_2111_05238.step3Term1`, `step3Term2`: unmasked nonnegative
  terms appearing in `B'_{ij1}` and `B'_{ij2}`.
* `Papers.arxiv_2111_05238.step3Noise1`, `step3Noise2`: additive mask noise terms
  in `B_{ij1}` and `B_{ij2}`.
* `Papers.arxiv_2111_05238.Step3Bounds`: the four no-wraparound inequalities
  from Step 3 (`main.tex:280–285`).
* `Papers.arxiv_2111_05238.maskLocationFreshR`: modified Step 2 masking with
  independent random factors `r₁, r₂` (`main.tex:613`).

## Main results

* `Papers.arxiv_2111_05238.step3Diff_eq` and `step3_quadrant_test_iff`: exact
  Step 3 recovery `B_{ij} = r_{ij} S_j` and permutation-invariant quadrant check
  (`main.tex:255–285`).
* `Papers.arxiv_2111_05238.step3_quadrant_test_fresh_iff`: Step 3 correctness
  still holds when RS uses `24 * m` fresh masks `a_{ijh}` (Section 3.1 Remark,
  `main.tex:535–537`).
* `Papers.arxiv_2111_05238.step3Bounds_of_bitLengths`: bit-length bounds
  matching Eq. (2) imply `Step3Bounds`.
* `Papers.arxiv_2111_05238.step7K_eq` and `step7_circle_test_iff`: exact Step 7
  distance check `K = r₃ ((x_{CP} - x_{SV})² + (y_{CP} - y_{SV})² - R²)`
  (`main.tex:320–338`), together with `step7K_sign_typo_counterexample` documenting
  the sign typo on `main.tex:329`.
* `Papers.arxiv_2111_05238.step3DiffFreshR_false_negative` and
  `step3DiffFreshR_false_positive`: using fresh `r_{ij1} ≠ r_{ij2}` violates
  Step 3 correctness (Section 3.2 Remark, `main.tex:613`).
-/

public section

namespace Papers.arxiv_2111_05238

/-! ### Step 3 Correctness (`main.tex:253–292`) -/

/-- The unmasked inner sum `x_V y_{Nij'} + y_V x_{Nij} + x_{Nij'} y_{Nij}`
appearing in `B'_{ij1}` (`main.tex:261`). -/
@[expose] def step3Term1 (Q : Quadrant ℕ) (P : Point ℕ) (j : Fin 4) : ℕ :=
  let v := Q.vertex j
  let v' := Q.vertex (j + 1)
  P.x * v'.y + P.y * v.x + v'.x * v.y

/-- The unmasked inner sum `x_V y_{Nij} + y_V x_{Nij'} + x_{Nij} y_{Nij'}`
appearing in `B'_{ij2}` (`main.tex:267`). -/
@[expose] def step3Term2 (Q : Quadrant ℕ) (P : Point ℕ) (j : Fin 4) : ℕ :=
  let v := Q.vertex j
  let v' := Q.vertex (j + 1)
  P.x * v.y + P.y * v'.x + v.x * v'.y

/-- The linear noise combination `x_V a_{j4} + y_V a_{j1} + a_{j6}` in `B_{ij1}`
(`main.tex:259`). -/
@[expose] def step3Noise1 (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (j : Fin 4) : ℕ :=
  P.x * a j 3 + P.y * a j 0 + a j 5

/-- The linear noise combination `x_V a_{j2} + y_V a_{j3} + a_{j5}` in `B_{ij2}`
(`main.tex:284`). -/
@[expose] def step3Noise2 (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (j : Fin 4) : ℕ :=
  P.x * a j 1 + P.y * a j 2 + a j 4

/-- The four Step 3 no-wraparound bounds (`main.tex:280–285`) ensuring exact
removal of the modulus `p` and cancellation of the `a_{jh}` noise modulo `α²`. -/
def Step3Bounds (p α : ℕ) (Q : Quadrant ℕ) (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ)
    (r : Fin 4 → ℕ) (j : Fin 4) : Prop :=
  r j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) < p ∧
  r j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) < p ∧
  r j * α * step3Noise1 P a j < α ^ 2 ∧
  r j * α * step3Noise2 P a j < α ^ 2

/-- Characterization of `Step3Bounds` by its four no-wraparound inequalities. -/
theorem step3Bounds_iff (p α : ℕ) (Q : Quadrant ℕ) (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ)
    (r : Fin 4 → ℕ) (j : Fin 4) :
    Step3Bounds p α Q P a r j ↔
      r j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) < p ∧
      r j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) < p ∧
      r j * α * step3Noise1 P a j < α ^ 2 ∧
      r j * α * step3Noise2 P a j < α ^ 2 :=
  Iff.rfl

private lemma div_alpha_sq_of_noise_lt {α t noise : ℕ} (hnoise : noise < α ^ 2) :
    step3BPrime α (α ^ 2 * t + noise) = t := by
  have hpos : 0 < α ^ 2 := Nat.pos_of_ne_zero (by intro h; omega)
  rw [step3BPrime_eq_div, Nat.mul_add_div hpos, Nat.div_eq_of_lt hnoise, add_zero]

/-- Monotonicity lower bound on `step3Noise1`: the additive mask `a j 5` is at most
`step3Noise1 P a j`. -/
theorem step3Noise1_ge_a5 (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (j : Fin 4) :
    a j 5 ≤ step3Noise1 P a j := by
  simp only [step3Noise1]
  omega

/-- Exact integer recovery of `B_{ij1}` in Step 3 (`main.tex:256–259`). -/
theorem step3B1_eq {p α : ℕ} [Fact (Nat.Prime p)] {s : ZMod p} (hs : s ≠ 0)
    (Q : Quadrant ℕ) (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (r : Fin 4 → ℕ) (j : Fin 4)
    (hb : r j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) < p) :
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun k h ↦ (a k h : ZMod p))
    let A := maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r k : ZMod p))
    step3B1 p s (A j) = r j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) := by
  intro EN A
  have hmod :
      s⁻¹ * (A j).a1 =
        ((r j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) : ℕ) : ZMod p) := by
    simp only [A, EN, maskLocationRaw_a1, maskQuadrant_e1, maskQuadrant_e4, maskQuadrant_e6,
      step3Term1, step3Noise1, Quadrant.map_vertex, Point.map_x, Point.map_y]
    push_cast
    have hmul : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
    calc
      s⁻¹ * ((r j : ZMod p) * (α : ZMod p) *
          ((P.x : ZMod p) * (s * ((Q.vertex (j + 1)).y * (α : ZMod p) + a j 3)) +
            (P.y : ZMod p) * (s * ((Q.vertex j).x * (α : ZMod p) + a j 0)) +
            s * ((Q.vertex (j + 1)).x * (Q.vertex j).y * (α : ZMod p) + a j 5)))
          = (s⁻¹ * s) * ((r j : ZMod p) * ((α : ZMod p) ^ 2 *
              ((P.x : ZMod p) * (Q.vertex (j + 1)).y + (P.y : ZMod p) * (Q.vertex j).x +
                (Q.vertex (j + 1)).x * (Q.vertex j).y) +
              (α : ZMod p) * ((P.x : ZMod p) * a j 3 + (P.y : ZMod p) * a j 0 + a j 5))) := by
            ring
      _ = _ := by rw [hmul, one_mul]
  exact step3B1_eq_of_eq_natCast hmod hb

/-- Exact integer recovery of `B_{ij2}` in Step 3 (`main.tex:265`). -/
theorem step3B2_eq {p α : ℕ} [Fact (Nat.Prime p)] {s : ZMod p} (hs : s ≠ 0)
    (Q : Quadrant ℕ) (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (r : Fin 4 → ℕ) (j : Fin 4)
    (hb : r j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) < p) :
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun k h ↦ (a k h : ZMod p))
    let A := maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r k : ZMod p))
    step3B2 p s (A j) = r j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) := by
  intro EN A
  have hmod :
      s⁻¹ * (A j).a2 =
        ((r j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) : ℕ) : ZMod p) := by
    simp only [A, EN, maskLocationRaw_a2, maskQuadrant_e2, maskQuadrant_e3, maskQuadrant_e5,
      step3Term2, step3Noise2, Quadrant.map_vertex, Point.map_x, Point.map_y]
    push_cast
    have hmul : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
    calc
      s⁻¹ * ((r j : ZMod p) * (α : ZMod p) *
          ((P.x : ZMod p) * (s * ((Q.vertex j).y * (α : ZMod p) + a j 1)) +
            (P.y : ZMod p) * (s * ((Q.vertex (j + 1)).x * (α : ZMod p) + a j 2)) +
            s * ((Q.vertex j).x * (Q.vertex (j + 1)).y * (α : ZMod p) + a j 4)))
          = (s⁻¹ * s) * ((r j : ZMod p) * ((α : ZMod p) ^ 2 *
              ((P.x : ZMod p) * (Q.vertex j).y + (P.y : ZMod p) * (Q.vertex (j + 1)).x +
                (Q.vertex j).x * (Q.vertex (j + 1)).y) +
              (α : ZMod p) * ((P.x : ZMod p) * a j 1 + (P.y : ZMod p) * a j 2 + a j 4))) := by
            ring
      _ = _ := by rw [hmul, one_mul]
  exact step3B2_eq_of_eq_natCast hmod hb

/-- Exact recovery of `B'_{ij1} = r_{ij} (x_V y_{Nij'} + y_V x_{Nij} + x_{Nij'} y_{Nij})`
(`main.tex:260–261`). -/
theorem step3B1Prime_eq {p α : ℕ} [Fact (Nat.Prime p)] {s : ZMod p} (hs : s ≠ 0)
    (Q : Quadrant ℕ) (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (r : Fin 4 → ℕ) (j : Fin 4)
    (hb : Step3Bounds p α Q P a r j) :
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun k h ↦ (a k h : ZMod p))
    let A := maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r k : ZMod p))
    step3BPrime α (step3B1 p s (A j)) = r j * step3Term1 Q P j := by
  intro EN A
  rw [step3B1_eq hs Q P a r j hb.1]
  have hrewrite :
      r j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) =
        α ^ 2 * (r j * step3Term1 Q P j) + r j * α * step3Noise1 P a j := by
    ring
  rw [hrewrite]
  exact div_alpha_sq_of_noise_lt hb.2.2.1

/-- Exact recovery of `B'_{ij2} = r_{ij} (x_V y_{Nij} + y_V x_{Nij'} + x_{Nij} y_{Nij'})`
(`main.tex:266–267`). -/
theorem step3B2Prime_eq {p α : ℕ} [Fact (Nat.Prime p)] {s : ZMod p} (hs : s ≠ 0)
    (Q : Quadrant ℕ) (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (r : Fin 4 → ℕ) (j : Fin 4)
    (hb : Step3Bounds p α Q P a r j) :
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun k h ↦ (a k h : ZMod p))
    let A := maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r k : ZMod p))
    step3BPrime α (step3B2 p s (A j)) = r j * step3Term2 Q P j := by
  intro EN A
  rw [step3B2_eq hs Q P a r j hb.2.1]
  have hrewrite :
      r j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) =
        α ^ 2 * (r j * step3Term2 Q P j) + r j * α * step3Noise2 P a j := by
    ring
  rw [hrewrite]
  exact div_alpha_sq_of_noise_lt hb.2.2.2

/-- Exact Step 3 signed-score recovery: `B_{ij} = r_{ij} S_j` (`main.tex:270–274`). -/
theorem step3Diff_eq {p α : ℕ} [Fact (Nat.Prime p)] {s : ZMod p} (hs : s ≠ 0)
    (Q : Quadrant ℕ) (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (r : Fin 4 → ℕ) (j : Fin 4)
    (hb : Step3Bounds p α Q P a r j) :
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun k h ↦ (a k h : ZMod p))
    let A := maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r k : ZMod p))
    step3Diff p α s (A j) =
      (r j : ℤ) * quadrantSideScore (Q.map Nat.cast) (P.map Nat.cast) j := by
  intro EN A
  rw [step3Diff_eq_sub_div, ← step3BPrime_eq_div, ← step3BPrime_eq_div,
    step3B2Prime_eq hs Q P a r j hb, step3B1Prime_eq hs Q P a r j hb,
    quadrantSideScore_eq_cross]
  simp only [step3Term1, step3Term2, Quadrant.map_vertex, Point.map_x, Point.map_y]
  push_cast
  ring

/-- Step 3 permutation-invariant quadrant membership correctness (`main.tex:276–277`):
for any positive `r_{ij}` and any vertex permutation `π ∈ S_4`, checking
`0 ≤ B_{i,π(j)}` for all `j` is equivalent to `PointInQuadrant Q P`. -/
theorem step3_quadrant_test_iff {p α : ℕ} [Fact (Nat.Prime p)] {s : ZMod p} (hs : s ≠ 0)
    (Q : Quadrant ℕ) (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (r : Fin 4 → ℕ)
    (hr : ∀ j, 0 < r j) (hb : ∀ j, Step3Bounds p α Q P a r j) (π : Equiv.Perm (Fin 4)) :
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun k h ↦ (a k h : ZMod p))
    let A := maskLocationPermuted p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r k : ZMod p)) π
    (∀ j : Fin 4, 0 ≤ step3Diff p α s (A j)) ↔
      PointInQuadrant (Q.map (Nat.cast : ℕ → ℤ)) (P.map (Nat.cast : ℕ → ℤ)) := by
  intro EN A
  rw [pointInQuadrant_iff]
  constructor
  · intro h j
    have hπ := h (π.symm j)
    change 0 ≤ step3Diff p α s
      (maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r k : ZMod p)) (π (π.symm j)))
      at hπ
    rw [Equiv.apply_symm_apply, step3Diff_eq hs Q P a r j (hb j)] at hπ
    have hrpos : (0 : ℤ) < (r j : ℤ) := Nat.cast_pos.mpr (hr j)
    exact nonneg_of_mul_nonneg_right hπ hrpos
  · intro h j
    change 0 ≤ step3Diff p α s
      (maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r k : ZMod p)) (π j))
    rw [step3Diff_eq hs Q P a r (π j) (hb (π j))]
    exact mul_nonneg (Nat.cast_nonneg _) (h (π j))

/-- Section 3.1 Remark (`main.tex:535–537`): replacing the 24 shared masks `a_{jh}`
with `24 * m` fresh masks `a_{ijh}` preserves Step 3 quadrant-membership
correctness for every node `i` of the quadtree. -/
theorem step3_quadrant_test_fresh_iff {m p α : ℕ} [Fact (Nat.Prime p)] {s : ZMod p}
    (hs : s ≠ 0) (N : Quadtree m ℕ) (P : Point ℕ) (a : Fin m → Fin 4 → Fin 6 → ℕ)
    (r : Fin m → Fin 4 → ℕ) (hr : ∀ i j, 0 < r i j)
    (hb : ∀ i j, Step3Bounds p α (N i) P (a i) (r i) j) (π : Fin m → Equiv.Perm (Fin 4))
    (i : Fin m) :
    let EN := maskQuadtreeFresh p (α : ZMod p) s (fun k ↦ (N k).map Nat.cast)
      (fun k j h ↦ (a k j h : ZMod p))
    let A := maskLocationPermuted p (α : ZMod p) (EN i) (P.map Nat.cast)
      (fun j ↦ (r i j : ZMod p)) (π i)
    (∀ j : Fin 4, 0 ≤ step3Diff p α s (A j)) ↔
      PointInQuadrant ((N i).map (Nat.cast : ℕ → ℤ)) (P.map (Nat.cast : ℕ → ℤ)) :=
  step3_quadrant_test_iff hs (N i) P (a i) (r i) (hr i) (hb i) (π i)

/-- Explicit arithmetic sufficiency connecting coordinate/mask/randomness bounds to
`Step3Bounds` (`main.tex:280–292`). In particular, when coordinates lie in `[0, M]`,
`a_{jh} < A`, `r_{ij} < R`, `R * (2 * M + 1) * A ≤ α`, and
`R * (3 * M ^ 2 + 1) * α ^ 2 ≤ p`, all four Step 3 inequalities hold strictly. -/
theorem step3Bounds_of_bitLengths {p α M A R : ℕ} (Q : Quadrant ℕ) (P : Point ℕ)
    (a : Fin 4 → Fin 6 → ℕ) (r : Fin 4 → ℕ) (j : Fin 4)
    (hPx : P.x ≤ M) (hPy : P.y ≤ M) (hQx : ∀ k, (Q.vertex k).x ≤ M)
    (hQy : ∀ k, (Q.vertex k).y ≤ M) (ha : ∀ k h, a k h < A) (hr : r j < R)
    (hα : 0 < α) (hA : 0 < A) (hnoise : R * (2 * M + 1) * A ≤ α)
    (hp : R * (3 * M ^ 2 + 1) * α ^ 2 ≤ p) :
    Step3Bounds p α Q P a r j := by
  have hN1 : step3Noise1 P a j < (2 * M + 1) * A := by
    have h1 : P.x * a j 3 ≤ M * A := Nat.mul_le_mul hPx (ha j 3).le
    have h2 : P.y * a j 0 ≤ M * A := Nat.mul_le_mul hPy (ha j 0).le
    have h3 : a j 5 < A := ha j 5
    have h2MA : (2 * M + 1) * A = M * A + M * A + A := by ring
    simp only [step3Noise1]
    omega
  have hN2 : step3Noise2 P a j < (2 * M + 1) * A := by
    have h1 : P.x * a j 1 ≤ M * A := Nat.mul_le_mul hPx (ha j 1).le
    have h2 : P.y * a j 2 ≤ M * A := Nat.mul_le_mul hPy (ha j 2).le
    have h3 : a j 4 < A := ha j 4
    have h2MA : (2 * M + 1) * A = M * A + M * A + A := by ring
    simp only [step3Noise2]
    omega
  have hT1 : step3Term1 Q P j ≤ 3 * M ^ 2 := by
    have h1 : P.x * (Q.vertex (j + 1)).y ≤ M * M := Nat.mul_le_mul hPx (hQy (j + 1))
    have h2 : P.y * (Q.vertex j).x ≤ M * M := Nat.mul_le_mul hPy (hQx j)
    have h3 : (Q.vertex (j + 1)).x * (Q.vertex j).y ≤ M * M :=
      Nat.mul_le_mul (hQx (j + 1)) (hQy j)
    have hsq : M * M = M ^ 2 := (sq M).symm
    simp only [step3Term1]
    omega
  have hT2 : step3Term2 Q P j ≤ 3 * M ^ 2 := by
    have h1 : P.x * (Q.vertex j).y ≤ M * M := Nat.mul_le_mul hPx (hQy j)
    have h2 : P.y * (Q.vertex (j + 1)).x ≤ M * M := Nat.mul_le_mul hPy (hQx (j + 1))
    have h3 : (Q.vertex j).x * (Q.vertex (j + 1)).y ≤ M * M :=
      Nat.mul_le_mul (hQx j) (hQy (j + 1))
    have hsq : M * M = M ^ 2 := (sq M).symm
    simp only [step3Term2]
    omega
  have hrpos : r j ≤ R := hr.le
  have hMApos : 0 < (2 * M + 1) * A := Nat.mul_pos (Nat.succ_pos _) hA
  have hB3 : r j * α * step3Noise1 P a j < α ^ 2 := by
    have h1 : r j * step3Noise1 P a j < R * ((2 * M + 1) * A) := by
      calc
        r j * step3Noise1 P a j ≤ r j * ((2 * M + 1) * A) := Nat.mul_le_mul_left _ hN1.le
        _ < R * ((2 * M + 1) * A) := Nat.mul_lt_mul_of_pos_right hr hMApos
    have h2 : r j * step3Noise1 P a j < α :=
      lt_of_lt_of_le h1 (by simpa [Nat.mul_assoc] using hnoise)
    have h3 : r j * α * step3Noise1 P a j = α * (r j * step3Noise1 P a j) := by ring
    rw [h3, sq]
    exact Nat.mul_lt_mul_of_pos_left h2 hα
  have hB4 : r j * α * step3Noise2 P a j < α ^ 2 := by
    have h1 : r j * step3Noise2 P a j < R * ((2 * M + 1) * A) := by
      calc
        r j * step3Noise2 P a j ≤ r j * ((2 * M + 1) * A) := Nat.mul_le_mul_left _ hN2.le
        _ < R * ((2 * M + 1) * A) := Nat.mul_lt_mul_of_pos_right hr hMApos
    have h2 : r j * step3Noise2 P a j < α :=
      lt_of_lt_of_le h1 (by simpa [Nat.mul_assoc] using hnoise)
    have h3 : r j * α * step3Noise2 P a j = α * (r j * step3Noise2 P a j) := by ring
    rw [h3, sq]
    exact Nat.mul_lt_mul_of_pos_left h2 hα
  have hB1 : r j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) < p := by
    have hexp : r j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) =
        r j * step3Term1 Q P j * α ^ 2 + r j * α * step3Noise1 P a j := by ring
    rw [hexp]
    have hle1 : r j * step3Term1 Q P j * α ^ 2 ≤ R * (3 * M ^ 2) * α ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hrpos hT1)
    have hle2 : R * (3 * M ^ 2) * α ^ 2 + α ^ 2 ≤ R * (3 * M ^ 2 + 1) * α ^ 2 := by
      have hR1 : 1 ≤ R := by omega
      have hsub : R * (3 * M ^ 2 + 1) * α ^ 2 = R * (3 * M ^ 2) * α ^ 2 + R * α ^ 2 := by ring
      rw [hsub]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hR1) _
    omega
  have hB2 : r j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) < p := by
    have hexp : r j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) =
        r j * step3Term2 Q P j * α ^ 2 + r j * α * step3Noise2 P a j := by ring
    rw [hexp]
    have hle1 : r j * step3Term2 Q P j * α ^ 2 ≤ R * (3 * M ^ 2) * α ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hrpos hT2)
    have hle2 : R * (3 * M ^ 2) * α ^ 2 + α ^ 2 ≤ R * (3 * M ^ 2 + 1) * α ^ 2 := by
      have hR1 : 1 ≤ R := by omega
      have hsub : R * (3 * M ^ 2 + 1) * α ^ 2 = R * (3 * M ^ 2) * α ^ 2 + R * α ^ 2 := by ring
      rw [hsub]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hR1) _
    omega
  exact ⟨hB1, hB2, hB3, hB4⟩

/-- Point-specific arithmetic sufficiency for `Step3Bounds` when all quadrant
coordinates lie in `[0, M]` and all masks `a j h` are bounded by `Amax`. -/
theorem step3Bounds_of_point_bounds {p α M Amax : ℕ} (Q : Quadrant ℕ) (P : Point ℕ)
    (a : Fin 4 → Fin 6 → ℕ) (r : Fin 4 → ℕ) (j : Fin 4)
    (hQx : ∀ k, (Q.vertex k).x ≤ M) (hQy : ∀ k, (Q.vertex k).y ≤ M)
    (ha : ∀ h, a j h ≤ Amax)
    (hnoise : r j * α * ((P.x + P.y + 1) * Amax) < α ^ 2)
    (hp : r j * (α ^ 2 * ((P.x + P.y + M) * M) + α * ((P.x + P.y + 1) * Amax)) < p) :
    Step3Bounds p α Q P a r j := by
  have hN1 : step3Noise1 P a j ≤ (P.x + P.y + 1) * Amax := by
    have h1 : P.x * a j 3 ≤ P.x * Amax := Nat.mul_le_mul_left _ (ha 3)
    have h2 : P.y * a j 0 ≤ P.y * Amax := Nat.mul_le_mul_left _ (ha 0)
    have h3 : a j 5 ≤ Amax := ha 5
    have hsum : (P.x + P.y + 1) * Amax = P.x * Amax + P.y * Amax + Amax := by ring
    simp only [step3Noise1]
    omega
  have hN2 : step3Noise2 P a j ≤ (P.x + P.y + 1) * Amax := by
    have h1 : P.x * a j 1 ≤ P.x * Amax := Nat.mul_le_mul_left _ (ha 1)
    have h2 : P.y * a j 2 ≤ P.y * Amax := Nat.mul_le_mul_left _ (ha 2)
    have h3 : a j 4 ≤ Amax := ha 4
    have hsum : (P.x + P.y + 1) * Amax = P.x * Amax + P.y * Amax + Amax := by ring
    simp only [step3Noise2]
    omega
  have hT1 : step3Term1 Q P j ≤ (P.x + P.y + M) * M := by
    have h1 : P.x * (Q.vertex (j + 1)).y ≤ P.x * M := Nat.mul_le_mul_left _ (hQy (j + 1))
    have h2 : P.y * (Q.vertex j).x ≤ P.y * M := Nat.mul_le_mul_left _ (hQx j)
    have h3 : (Q.vertex (j + 1)).x * (Q.vertex j).y ≤ M * M :=
      Nat.mul_le_mul (hQx (j + 1)) (hQy j)
    have hsum : (P.x + P.y + M) * M = P.x * M + P.y * M + M * M := by ring
    simp only [step3Term1]
    omega
  have hT2 : step3Term2 Q P j ≤ (P.x + P.y + M) * M := by
    have h1 : P.x * (Q.vertex j).y ≤ P.x * M := Nat.mul_le_mul_left _ (hQy j)
    have h2 : P.y * (Q.vertex (j + 1)).x ≤ P.y * M := Nat.mul_le_mul_left _ (hQx (j + 1))
    have h3 : (Q.vertex j).x * (Q.vertex (j + 1)).y ≤ M * M :=
      Nat.mul_le_mul (hQx j) (hQy (j + 1))
    have hsum : (P.x + P.y + M) * M = P.x * M + P.y * M + M * M := by ring
    simp only [step3Term2]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hT1)
        (Nat.mul_le_mul_left _ hN1))) hp
  · exact lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hT2)
        (Nat.mul_le_mul_left _ hN2))) hp
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hN1) hnoise
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hN2) hnoise

/-! ### Step 7 Circle-Range Query Correctness (`main.tex:320–339`) -/

/-- The Step 7 noise combination `α' (x_{SV} d₁ + y_{SV} d₂) + r₁ d₃ + r₂ d₄`
(`main.tex:324`). -/
@[expose] def step7Noise (α' : ℕ) (P_SV : Point ℕ) (d : Fin 4 → ℕ) (r₁ r₂ : ℕ) : ℕ :=
  α' * (P_SV.x * d 0 + P_SV.y * d 1) + r₁ * d 2 + r₂ * d 3

/-- The Step 7 no-wraparound bounds (`main.tex:335–337`, with `r₅` on line 337
corrected to `r₃`). -/
def Step7Bounds (p' α' : ℕ) (P_CP P_SV : Point ℕ) (d : Fin 4 → ℕ) (r₁ r₂ r₃ : ℕ) : Prop :=
  r₃ * (α' ^ 2 * (P_CP.x * P_SV.x + P_CP.y * P_SV.y) + step7Noise α' P_SV d r₁ r₂) < p' ∧
  r₃ * step7Noise α' P_SV d r₁ r₂ < α' ^ 2

/-- Exact recovery of `J` in Step 7 (`main.tex:322–324`). -/
theorem step7J_eq {p' α' : ℕ} [Fact (Nat.Prime p')] {s' : ZMod p'} (hs' : s' ≠ 0)
    (P_CP P_SV : Point ℕ) (d : Fin 4 → ℕ) (r₁ r₂ r₃ : ℕ)
    (hb : r₃ * (α' ^ 2 * (P_CP.x * P_SV.x + P_CP.y * P_SV.y) +
      step7Noise α' P_SV d r₁ r₂) < p') :
    let D := rcMaskD p' (α' : ZMod p') s' (P_CP.map Nat.cast) (fun k ↦ (d k : ZMod p'))
    let F := srvMaskF p' (α' : ZMod p') D (P_SV.map Nat.cast)
      (r₁ : ZMod p') (r₂ : ZMod p') (r₃ : ZMod p')
    step7J p' s' F =
      r₃ * (α' ^ 2 * (P_CP.x * P_SV.x + P_CP.y * P_SV.y) + step7Noise α' P_SV d r₁ r₂) := by
  intro D F
  have hmod :
      s'⁻¹ * F = ((r₃ * (α' ^ 2 * (P_CP.x * P_SV.x + P_CP.y * P_SV.y) +
        step7Noise α' P_SV d r₁ r₂) : ℕ) : ZMod p') := by
    dsimp only [F, D]
    rw [srvMaskF_rcMaskD, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
    simp only [step7Noise, Point.map_x, Point.map_y]
    push_cast
    ring
  exact step7J_eq_of_eq_natCast hmod hb

/-- Exact recovery of `J' = r₃ (x_{CP} x_{SV} + y_{CP} y_{SV})` (`main.tex:325`). -/
theorem step7JPrime_eq {p' α' : ℕ} [Fact (Nat.Prime p')] {s' : ZMod p'} (hs' : s' ≠ 0)
    (P_CP P_SV : Point ℕ) (d : Fin 4 → ℕ) (r₁ r₂ r₃ : ℕ)
    (hb : Step7Bounds p' α' P_CP P_SV d r₁ r₂ r₃) :
    let D := rcMaskD p' (α' : ZMod p') s' (P_CP.map Nat.cast) (fun k ↦ (d k : ZMod p'))
    let F := srvMaskF p' (α' : ZMod p') D (P_SV.map Nat.cast)
      (r₁ : ZMod p') (r₂ : ZMod p') (r₃ : ZMod p')
    step7JPrime α' (step7J p' s' F) = r₃ * (P_CP.x * P_SV.x + P_CP.y * P_SV.y) := by
  intro D F
  rw [step7JPrime_eq_div, ← step3BPrime_eq_div, step7J_eq hs' P_CP P_SV d r₁ r₂ r₃ hb.1]
  have hrewrite :
      r₃ * (α' ^ 2 * (P_CP.x * P_SV.x + P_CP.y * P_SV.y) + step7Noise α' P_SV d r₁ r₂) =
        α' ^ 2 * (r₃ * (P_CP.x * P_SV.x + P_CP.y * P_SV.y)) +
          r₃ * step7Noise α' P_SV d r₁ r₂ := by
    ring
  rw [hrewrite]
  exact div_alpha_sq_of_noise_lt hb.2

/-- Exact recovery of `K = r₃ ((x_{CP} - x_{SV})² + (y_{CP} - y_{SV})² - R²)`
(`main.tex:326–329`, with the sign typo in line 329 corrected). -/
theorem step7K_eq {p' α' : ℕ} [Fact (Nat.Prime p')] {s' : ZMod p'} (hs' : s' ≠ 0)
    (P_CP P_SV : Point ℕ) (R : ℤ) (d : Fin 4 → ℕ) (r₁ r₂ r₃ : ℕ)
    (hb : Step7Bounds p' α' P_CP P_SV d r₁ r₂ r₃) :
    let D := rcMaskD p' (α' : ZMod p') s' (P_CP.map Nat.cast) (fun k ↦ (d k : ZMod p'))
    let F := srvMaskF p' (α' : ZMod p') D (P_SV.map Nat.cast)
      (r₁ : ZMod p') (r₂ : ZMod p') (r₃ : ZMod p')
    let E := rcE (P_CP.map Nat.cast) R
    let I := srvI (P_SV.map Nat.cast) E (r₃ : ℤ)
    step7K I (step7JPrime α' (step7J p' s' F)) =
      (r₃ : ℤ) * (((P_CP.x : ℤ) - (P_SV.x : ℤ)) ^ 2 +
        ((P_CP.y : ℤ) - (P_SV.y : ℤ)) ^ 2 - R ^ 2) := by
  intro D F E I
  rw [step7JPrime_eq hs' P_CP P_SV d r₁ r₂ r₃ hb]
  dsimp only [I, E]
  rw [step7K_srvI_rcE]
  simp only [Point.map_x, Point.map_y]
  push_cast
  ring

/-- Step 7 circle-range test (`main.tex:331`): for `0 < r₃`, `K ≤ 0` iff the
squared Euclidean distance between RC and SRV is at most `R²`. -/
theorem step7_circle_test_iff {p' α' : ℕ} [Fact (Nat.Prime p')] {s' : ZMod p'}
    (hs' : s' ≠ 0) (P_CP P_SV : Point ℕ) (R : ℤ) (d : Fin 4 → ℕ) (r₁ r₂ r₃ : ℕ)
    (hr₃ : 0 < r₃) (hb : Step7Bounds p' α' P_CP P_SV d r₁ r₂ r₃) :
    let D := rcMaskD p' (α' : ZMod p') s' (P_CP.map Nat.cast) (fun k ↦ (d k : ZMod p'))
    let F := srvMaskF p' (α' : ZMod p') D (P_SV.map Nat.cast)
      (r₁ : ZMod p') (r₂ : ZMod p') (r₃ : ZMod p')
    let E := rcE (P_CP.map Nat.cast) R
    let I := srvI (P_SV.map Nat.cast) E (r₃ : ℤ)
    step7K I (step7JPrime α' (step7J p' s' F)) ≤ 0 ↔
      ((P_CP.x : ℤ) - (P_SV.x : ℤ)) ^ 2 + ((P_CP.y : ℤ) - (P_SV.y : ℤ)) ^ 2 ≤ R ^ 2 := by
  intro D F E I
  rw [step7K_eq hs' P_CP P_SV R d r₁ r₂ r₃ hb]
  have hrpos : (0 : ℤ) < (r₃ : ℤ) := Nat.cast_pos.mpr hr₃
  constructor
  · intro h
    have hnonpos :
        ((P_CP.x : ℤ) - (P_SV.x : ℤ)) ^ 2 + ((P_CP.y : ℤ) - (P_SV.y : ℤ)) ^ 2 - R ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h hrpos
    linarith
  · intro h
    have hnonpos :
        ((P_CP.x : ℤ) - (P_SV.x : ℤ)) ^ 2 + ((P_CP.y : ℤ) - (P_SV.y : ℤ)) ^ 2 - R ^ 2 ≤ 0 := by
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hrpos.le hnonpos

private lemma three_ne_zero_96797 : (3 : ZMod 96797) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  change (3 % 96797 : ℕ) = 0 at hval
  omega

/-- Witness documenting the typographical minus sign in `main.tex:329`: on a valid
Step 7 execution (`p' = 96797`, `α' = 31`, `s' = 3`, `P_CP = (1, 1)`, `P_SV = (1, 2)`,
`R = 1`, `d = 2`, `r₁ = r₂ = r₃ = 2`), `K = I - 2 J' = 0` whereas the literal
expression `r₃ * ((x_{CP} - x_{SV})² - (y_{CP} - y_{SV})² - R²)` evaluates to `-4`. -/
theorem step7K_sign_typo_counterexample :
    let p' : ℕ := 96797
    let α' : ℕ := 31
    let P_CP : Point ℕ := ⟨1, 1⟩
    let P_SV : Point ℕ := ⟨1, 2⟩
    let R : ℤ := 1
    let d : Fin 4 → ℕ := fun _ ↦ 2
    let r₁ : ℕ := 2
    let r₂ : ℕ := 2
    let r₃ : ℕ := 2
    let s' : ZMod p' := 3
    let D := rcMaskD p' (α' : ZMod p') s' (P_CP.map Nat.cast) (fun k ↦ (d k : ZMod p'))
    let F := srvMaskF p' (α' : ZMod p') D (P_SV.map Nat.cast)
      (r₁ : ZMod p') (r₂ : ZMod p') (r₃ : ZMod p')
    let E := rcE (P_CP.map Nat.cast) R
    let I := srvI (P_SV.map Nat.cast) E (r₃ : ℤ)
    Nat.Prime p' ∧ Step7Bounds p' α' P_CP P_SV d r₁ r₂ r₃ ∧
    step7K I (step7JPrime α' (step7J p' s' F)) ≠
      (r₃ : ℤ) * (((P_CP.x : ℤ) - (P_SV.x : ℤ)) ^ 2 -
        ((P_CP.y : ℤ) - (P_SV.y : ℤ)) ^ 2 - R ^ 2) := by
  dsimp only
  have hp' : Nat.Prime 96797 := by norm_num
  have : Fact (Nat.Prime 96797) := ⟨hp'⟩
  have hb : Step7Bounds 96797 31 ⟨1, 1⟩ ⟨1, 2⟩ (fun _ ↦ 2) 2 2 2 := by
    refine ⟨?_, ?_⟩ <;> simp [step7Noise]
  refine ⟨hp', hb, ?_⟩
  rw [step7K_eq three_ne_zero_96797 ⟨1, 1⟩ ⟨1, 2⟩ 1 (fun _ ↦ 2) 2 2 2 hb]
  norm_num

/-! ### Section 3.2 Remark: Fresh `r_{ij1} ≠ r_{ij2}` Breaks Step 3 (`main.tex:613`) -/

/-- Modified Step 2 masking using independent random factors `r₁ j` and `r₂ j` for
`A_{ij1}` and `A_{ij2}` respectively (`main.tex:613`). -/
@[expose] def maskLocationFreshR (p : ℕ) (α : ZMod p) (EN : Fin 4 → MaskedVertex p)
    (P : Point (ZMod p)) (r₁ r₂ : Fin 4 → ZMod p) : Fin 4 → MaskedLocPair p :=
  fun j ↦
    let e := EN j
    { a1 := r₁ j * α * (P.x * e.e4 + P.y * e.e1 + e.e6)
      a2 := r₂ j * α * (P.x * e.e2 + P.y * e.e3 + e.e5) }

/-- With independent masks `r₁` and `r₂`, Step 3 yields
`B_{ij} = r₂ j * T₂ - r₁ j * T₁` with no common factor (`main.tex:613`). -/
theorem step3DiffFreshR_eq {p α : ℕ} [Fact (Nat.Prime p)] {s : ZMod p} (hs : s ≠ 0)
    (Q : Quadrant ℕ) (P : Point ℕ) (a : Fin 4 → Fin 6 → ℕ) (r₁ r₂ : Fin 4 → ℕ) (j : Fin 4)
    (hb1 : r₁ j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) < p)
    (hb2 : r₂ j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) < p)
    (hn1 : r₁ j * α * step3Noise1 P a j < α ^ 2)
    (hn2 : r₂ j * α * step3Noise2 P a j < α ^ 2) :
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun k h ↦ (a k h : ZMod p))
    let A := maskLocationFreshR p (α : ZMod p) EN (P.map Nat.cast)
      (fun k ↦ (r₁ k : ZMod p)) (fun k ↦ (r₂ k : ZMod p))
    step3Diff p α s (A j) =
      (r₂ j : ℤ) * (step3Term2 Q P j : ℤ) - (r₁ j : ℤ) * (step3Term1 Q P j : ℤ) := by
  intro EN A
  have h1 : step3BPrime α (step3B1 p s (A j)) = r₁ j * step3Term1 Q P j := by
    have hraw : (A j).a1 =
        (maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r₁ k : ZMod p)) j).a1 := rfl
    rw [step3B1_congr_a1 hraw, step3B1_eq hs Q P a r₁ j hb1]
    have hrewrite :
        r₁ j * (α ^ 2 * step3Term1 Q P j + α * step3Noise1 P a j) =
          α ^ 2 * (r₁ j * step3Term1 Q P j) + r₁ j * α * step3Noise1 P a j := by ring
    rw [hrewrite]
    exact div_alpha_sq_of_noise_lt hn1
  have h2 : step3BPrime α (step3B2 p s (A j)) = r₂ j * step3Term2 Q P j := by
    have hraw : (A j).a2 =
        (maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun k ↦ (r₂ k : ZMod p)) j).a2 := rfl
    rw [step3B2_congr_a2 hraw, step3B2_eq hs Q P a r₂ j hb2]
    have hrewrite :
        r₂ j * (α ^ 2 * step3Term2 Q P j + α * step3Noise2 P a j) =
          α ^ 2 * (r₂ j * step3Term2 Q P j) + r₂ j * α * step3Noise2 P a j := by ring
    rw [hrewrite]
    exact div_alpha_sq_of_noise_lt hn2
  rw [step3Diff_eq_sub_div, ← step3BPrime_eq_div, ← step3BPrime_eq_div, h1, h2]
  push_cast
  ring

/-- Section 3.2 Remark (`main.tex:613`), false-negative failure: even when `P` lies
strictly inside the quadrant (`S_j > 0`) and all Step 3 no-wraparound bounds hold,
choosing independent `r₁ ≠ r₂` can make `B_{ij} < 0`. -/
theorem step3DiffFreshR_false_negative :
    let p : ℕ := 96797
    let α : ℕ := 31
    let Q : Quadrant ℕ := axisRect 1 1 3 3
    let P : Point ℕ := ⟨2, 2⟩
    let a : Fin 4 → Fin 6 → ℕ := fun _ _ ↦ 2
    let r₁ : Fin 4 → ℕ := fun _ ↦ 3
    let r₂ : Fin 4 → ℕ := fun _ ↦ 2
    let s : ZMod p := 3
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun k h ↦ (a k h : ZMod p))
    let A := maskLocationFreshR p (α : ZMod p) EN (P.map Nat.cast)
      (fun k ↦ (r₁ k : ZMod p)) (fun k ↦ (r₂ k : ZMod p))
    Nat.Prime p ∧ PointInQuadrant (Q.map (Nat.cast : ℕ → ℤ)) (P.map (Nat.cast : ℕ → ℤ)) ∧
    step3Diff p α s (A 0) < 0 := by
  dsimp only
  have hp : Nat.Prime 96797 := by norm_num
  have : Fact (Nat.Prime 96797) := ⟨hp⟩
  refine ⟨hp, ?_, ?_⟩
  · rw [axisRect_map, pointInQuadrant_axisRect_iff (by norm_num) (by norm_num)]
    simp only [Point.map_x, Point.map_y]
    norm_num
  · rw [step3DiffFreshR_eq three_ne_zero_96797 (axisRect 1 1 3 3) ⟨2, 2⟩ (fun _ _ ↦ 2)
      (fun _ ↦ 3) (fun _ ↦ 2) 0
      (by simp [step3Term1, step3Noise1])
      (by simp [step3Term2, step3Noise2])
      (by simp [step3Noise1])
      (by simp [step3Noise2])]
    simp [step3Term1, step3Term2]

/-- Section 3.2 Remark (`main.tex:613`), false-positive failure: even when `P` lies
outside the quadrant (`S_0 < 0`) and all Step 3 no-wraparound bounds hold, choosing
independent `r₁ ≠ r₂` can make `B_{i0} > 0`. -/
theorem step3DiffFreshR_false_positive :
    let p : ℕ := 96797
    let α : ℕ := 31
    let Q : Quadrant ℕ := axisRect 1 2 3 4
    let P : Point ℕ := ⟨2, 1⟩
    let a : Fin 4 → Fin 6 → ℕ := fun _ _ ↦ 2
    let r₁ : Fin 4 → ℕ := fun _ ↦ 2
    let r₂ : Fin 4 → ℕ := fun _ ↦ 3
    let s : ZMod p := 3
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun k h ↦ (a k h : ZMod p))
    let A := maskLocationFreshR p (α : ZMod p) EN (P.map Nat.cast)
      (fun k ↦ (r₁ k : ZMod p)) (fun k ↦ (r₂ k : ZMod p))
    Nat.Prime p ∧ ¬ PointInQuadrant (Q.map (Nat.cast : ℕ → ℤ)) (P.map (Nat.cast : ℕ → ℤ)) ∧
    0 < step3Diff p α s (A 0) := by
  dsimp only
  have hp : Nat.Prime 96797 := by norm_num
  have : Fact (Nat.Prime 96797) := ⟨hp⟩
  refine ⟨hp, ?_, ?_⟩
  · rw [axisRect_map, pointInQuadrant_axisRect_iff (by norm_num) (by norm_num)]
    simp only [Point.map_x, Point.map_y]
    norm_num
  · rw [step3DiffFreshR_eq three_ne_zero_96797 (axisRect 1 2 3 4) ⟨2, 1⟩ (fun _ _ ↦ 2)
      (fun _ ↦ 2) (fun _ ↦ 3) 0
      (by simp [step3Term1, step3Noise1])
      (by simp [step3Term2, step3Noise2])
      (by simp [step3Noise1])
      (by simp [step3Noise2])]
    simp [step3Term1, step3Term2]

end Papers.arxiv_2111_05238
