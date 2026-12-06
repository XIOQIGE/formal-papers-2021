module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_13569.Defs
public import PaperLib.Geometry.Euclidean.PeriodicTorus

/-!
# Periodic Torus Wrap-Around Distance for Sea-Ice Floes (`arXiv:2105.13569`)

Formalizes the isolated-floe distance threshold $\sqrt{2}(r_1 + r_2)$, the 9-shift periodic
wrap-around distance on `[0, domainLen)^2`, its concrete isolated-floe separation witnesses, and the
exact equivalence with the canonical quotient metric on `EuclideanGeometry.PeriodicTorus (Fin 2)`
from `PaperLib.Geometry.Euclidean.PeriodicTorus`.

## Main declarations

* `Papers.arxiv_2105_13569.isolatedThreshold`,
  `Papers.arxiv_2105_13569.isolatedThreshold_def`: isolated-floe separation threshold
  $\sqrt{2}(r_1 + r_2)$.
* `Papers.arxiv_2105_13569.periodicTorusDist`,
  `Papers.arxiv_2105_13569.periodicTorusDist_def`,
  `Papers.arxiv_2105_13569.periodicTorusDist_le_dist`,
  `Papers.arxiv_2105_13569.periodicTorusDist_symm`,
  `Papers.arxiv_2105_13569.periodicTorusDist_nonneg`,
  `Papers.arxiv_2105_13569.periodicTorusDist_self`,
  `Papers.arxiv_2105_13569.periodicTorusDist_le_shift`,
  `Papers.arxiv_2105_13569.periodicTorusDist_triangle`,
  `Papers.arxiv_2105_13569.periodicTorusDist_50000_isolated_gt`: 9-shift periodic torus
  distance, its metric properties on `[0, domainLen)^2`, and isolated-floe separation bounds.
* `Papers.arxiv_2105_13569.torusFloePos`,
  `Papers.arxiv_2105_13569.torusFloePos_def`,
  `Papers.arxiv_2105_13569.torusFloeDist`,
  `Papers.arxiv_2105_13569.torusFloeDist_def`,
  `Papers.arxiv_2105_13569.torusFloeDist_symm`,
  `Papers.arxiv_2105_13569.torusFloeDist_nonneg`,
  `Papers.arxiv_2105_13569.torusFloeDist_self`,
  `Papers.arxiv_2105_13569.torusFloeDist_triangle`,
  `Papers.arxiv_2105_13569.periodicTorusDist_eq_dist_periodicTorusMk`,
  `Papers.arxiv_2105_13569.torusFloeDist_eq_periodicTorusDist`: canonical `PeriodicTorus`
  position and distance bridges and isometric equivalence on `[0, domainLen)^2`.

## Source correspondence

In `superfloe_arXiv.tex`:
* Section 3.2 (Algorithm 1, lines 402–443): isolated-floe threshold
  $\sqrt{2}(r_1 + r_2)$ and periodic wrap-around distance on the square domain `[0, L_d)^2`.
-/

public section

namespace Papers.arxiv_2105_13569

open Real

/-! ### 1. Isolated-Floe Threshold and 9-Shift Periodic Distance -/

/-- Isolated-floe distance threshold $\sqrt{2}(r_1 + r_2)$. -/
noncomputable def isolatedThreshold (r₁ r₂ : ℝ) : ℝ := Real.sqrt 2 * (r₁ + r₂)

theorem isolatedThreshold_def (r₁ r₂ : ℝ) :
    isolatedThreshold r₁ r₂ = Real.sqrt 2 * (r₁ + r₂) := by rfl

/-- Minimum periodic wrap-around distance on a square domain `[0, L_d)^2` along the 9 neighboring
integer period shifts `(n₀, n₁) ∈ {-1, 0, 1}²`. -/
noncomputable def periodicTorusDist (domainLen : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let shifts : List (ℤ × ℤ) :=
    [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]
  shifts.foldl
    (fun acc sh ↦ min acc (dist x (y + WithLp.toLp 2 ![domainLen * sh.1, domainLen * sh.2])))
    (dist x y)

theorem periodicTorusDist_def (domainLen : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    periodicTorusDist domainLen x y =
      [((-1 : ℤ), (-1 : ℤ)), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0),
        (1, 1)].foldl
        (fun acc sh ↦ min acc (dist x (y + WithLp.toLp 2 ![domainLen * sh.1, domainLen * sh.2])))
        (dist x y) := by rfl

/-- The periodic torus distance on `[0, domainLen)^2` never exceeds the raw Euclidean distance. -/
theorem periodicTorusDist_le_dist (domainLen : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    periodicTorusDist domainLen x y ≤ dist x y := by
  rw [periodicTorusDist_def]
  have hfold : ∀ (l : List (ℤ × ℤ)) (a : ℝ),
      l.foldl (fun acc sh ↦
        min acc (dist x (y + WithLp.toLp 2 ![domainLen * sh.1, domainLen * sh.2]))) a ≤ a := by
    intro l
    induction l with
    | nil => intro a; exact le_rfl
    | cons hd tl ih =>
      intro a
      exact (ih _).trans (min_le_left _ _)
  exact hfold
    [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]
    (dist x y)

private lemma periodicTorusDist_shift_neg (domainLen : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (a b : ℤ) :
    dist y (x + WithLp.toLp 2 ![domainLen * (a : ℝ), domainLen * (b : ℝ)]) =
      dist x (y + WithLp.toLp 2 ![domainLen * ((-a : ℤ) : ℝ), domainLen * ((-b : ℤ) : ℝ)]) := by
  have hneg : WithLp.toLp 2 ![domainLen * (a : ℝ), domainLen * (b : ℝ)] =
      -WithLp.toLp 2 ![domainLen * ((-a : ℤ) : ℝ), domainLen * ((-b : ℤ) : ℝ)] := by
    ext i; fin_cases i <;> simp [Int.cast_neg, mul_neg]
  rw [hneg, ← sub_eq_add_neg, dist_comm, dist_eq_norm, dist_eq_norm]
  congr 1; abel

/-- The periodic torus distance on `[0, domainLen)^2` is symmetric in `x` and `y`. -/
theorem periodicTorusDist_symm (domainLen : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    periodicTorusDist domainLen x y = periodicTorusDist domainLen y x := by
  rw [periodicTorusDist_def, periodicTorusDist_def]
  dsimp only [List.foldl_cons, List.foldl_nil]
  have h := periodicTorusDist_shift_neg domainLen x y
  rw [dist_comm y x, h (-1) (-1), h (-1) 0, h (-1) 1, h 0 (-1), h 0 0, h 0 1, h 1 (-1), h 1 0,
    h 1 1]
  simp only [Int.reduceNeg, neg_zero]
  ac_rfl

/-- The periodic torus distance is always nonnegative. -/
theorem periodicTorusDist_nonneg (domainLen : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ periodicTorusDist domainLen x y := by
  rw [periodicTorusDist_def]
  have hfold : ∀ (l : List (ℤ × ℤ)) (a : ℝ), 0 ≤ a →
      0 ≤ l.foldl (fun acc sh ↦
        min acc (dist x (y + WithLp.toLp 2 ![domainLen * sh.1, domainLen * sh.2]))) a := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons sh tl ih =>
      intro a ha
      exact ih _ (le_min ha dist_nonneg)
  exact hfold _ (dist x y) dist_nonneg

/-- The periodic torus distance from any point to itself vanishes. -/
theorem periodicTorusDist_self (domainLen : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    periodicTorusDist domainLen x x = 0 :=
  le_antisymm ((periodicTorusDist_le_dist domainLen x x).trans (by rw [dist_self]))
    (periodicTorusDist_nonneg domainLen x x)

private lemma foldl_min_le_acc {α : Type*} (g : α → ℝ) (l : List α) (acc : ℝ) :
    l.foldl (fun a x ↦ min a (g x)) acc ≤ acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons x tl ih => exact (ih _).trans (min_le_left _ _)

private lemma foldl_min_le_mem {α : Type*} (g : α → ℝ) (l : List α) (acc : ℝ) {x : α}
    (hx : x ∈ l) : l.foldl (fun a y ↦ min a (g y)) acc ≤ g x := by
  induction l generalizing acc with
  | nil => simp at hx
  | cons y tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact (foldl_min_le_acc g tl _).trans (min_le_right _ _)
    · exact ih _ htl

private lemma le_foldl_min {α : Type*} (g : α → ℝ) (l : List α) (acc B : ℝ)
    (hacc : B ≤ acc) (hl : ∀ x ∈ l, B ≤ g x) :
    B ≤ l.foldl (fun a y ↦ min a (g y)) acc := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons y tl ih =>
    exact ih _ (le_min hacc (hl y List.mem_cons_self))
      (fun z hz ↦ hl z (List.mem_cons_of_mem y hz))

private lemma periodicTorusDist_le_of_mem_shifts {domainLen : ℝ}
    {x y : EuclideanSpace ℝ (Fin 2)} {a b : ℤ}
    (hab : (a, b) ∈ ([(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0),
      (1, 1)] : List (ℤ × ℤ))) :
    periodicTorusDist domainLen x y ≤
      dist x (y + WithLp.toLp 2 ![domainLen * (a : ℝ), domainLen * (b : ℝ)]) := by
  rw [periodicTorusDist_def]
  have h := foldl_min_le_mem
    (fun sh : ℤ × ℤ ↦ dist x (y + WithLp.toLp 2 ![domainLen * sh.1, domainLen * sh.2]))
    [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]
    (dist x y) hab
  dsimp only at h
  exact h

private lemma abs_coord_sub_zero_le_shift {L x y : ℝ} (hL : 0 < L)
    (hx0 : 0 ≤ x) (hxL : x < L) (hy0 : 0 ≤ y) (hyL : y < L) {n : ℤ} (hn : n ≤ -2 ∨ 2 ≤ n) :
    |x - y| ≤ |x - (y + L * (n : ℝ))| := by
  have hxy_lt : |x - y| < L := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  rcases hn with hle | hge
  · have hn_le : (n : ℝ) ≤ -2 := by exact_mod_cast hle
    have hneg : x - (y + L * (n : ℝ)) ≥ L := by nlinarith
    have habs : |x - (y + L * (n : ℝ))| = x - (y + L * (n : ℝ)) := abs_of_nonneg (by linarith)
    linarith
  · have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    have hpos : (y + L * (n : ℝ)) - x ≥ L := by nlinarith
    have habs : |x - (y + L * (n : ℝ))| = (y + L * (n : ℝ)) - x := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    linarith

/-- On `[0, domainLen)^2`, the 9-shift minimum `periodicTorusDist` realizes the infimum over all
integer lattice translates `(n₀, n₁) ∈ ℤ²`. -/
theorem periodicTorusDist_le_shift {domainLen : ℝ} (hL : 0 < domainLen)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j : Fin 2, 0 ≤ x j ∧ x j < domainLen)
    (hy : ∀ j : Fin 2, 0 ≤ y j ∧ y j < domainLen) (n₀ n₁ : ℤ) :
    periodicTorusDist domainLen x y ≤
      dist x (y + WithLp.toLp 2 ![domainLen * (n₀ : ℝ), domainLen * (n₁ : ℝ)]) := by
  let m₀ : ℤ := if -1 ≤ n₀ ∧ n₀ ≤ 1 then n₀ else 0
  let m₁ : ℤ := if -1 ≤ n₁ ∧ n₁ ≤ 1 then n₁ else 0
  have hm₀_mem : m₀ = -1 ∨ m₀ = 0 ∨ m₀ = 1 := by dsimp [m₀]; split_ifs <;> omega
  have hm₁_mem : m₁ = -1 ∨ m₁ = 0 ∨ m₁ = 1 := by dsimp [m₁]; split_ifs <;> omega
  have hmem : (m₀, m₁) ∈ ([(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1),
      (1, 0), (1, 1)] : List (ℤ × ℤ)) := by
    rcases hm₀_mem with h0 | h0 | h0 <;> rcases hm₁_mem with h1 | h1 | h1 <;> simp [h0, h1]
  have h0 : |x.ofLp 0 - (y.ofLp 0 + domainLen * (m₀ : ℝ))| ≤
      |x.ofLp 0 - (y.ofLp 0 + domainLen * (n₀ : ℝ))| := by
    dsimp [m₀]
    split_ifs with h
    · exact le_rfl
    · simp only [Int.cast_zero, mul_zero, add_zero]
      exact abs_coord_sub_zero_le_shift hL (hx 0).1 (hx 0).2 (hy 0).1 (hy 0).2 (by omega)
  have h1 : |x.ofLp 1 - (y.ofLp 1 + domainLen * (m₁ : ℝ))| ≤
      |x.ofLp 1 - (y.ofLp 1 + domainLen * (n₁ : ℝ))| := by
    dsimp [m₁]
    split_ifs with h
    · exact le_rfl
    · simp only [Int.cast_zero, mul_zero, add_zero]
      exact abs_coord_sub_zero_le_shift hL (hx 1).1 (hx 1).2 (hy 1).1 (hy 1).2 (by omega)
  have hdist_le :
      dist x (y + WithLp.toLp 2 ![domainLen * (m₀ : ℝ), domainLen * (m₁ : ℝ)]) ≤
        dist x (y + WithLp.toLp 2 ![domainLen * (n₀ : ℝ), domainLen * (n₁ : ℝ)]) := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    exact add_le_add (sq_le_sq.mpr (by simpa [abs_abs] using h0))
      (sq_le_sq.mpr (by simpa [abs_abs] using h1))
  exact (periodicTorusDist_le_of_mem_shifts hmem).trans hdist_le

/-- Concrete isolated-floe separation witnesses on the `50000`-m periodic domain used in
Table 1 / Section 3.2 cluster deletion checks. -/
theorem periodicTorusDist_50000_isolated_gt :
    isolatedThreshold 1000 2500 <
        periodicTorusDist 50000 !₂[40000, 40000] !₂[15000, 15000] ∧
      isolatedThreshold 1000 1510 <
        periodicTorusDist 50000 !₂[40000, 40000] !₂[16000, 15000] := by
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hfold_ge : ∀ (x₀ x₁ y₀ y₁ B : ℝ), 0 ≤ B →
      (∀ a b : ℤ, a ∈ ([-1, 0, 1] : List ℤ) → b ∈ ([-1, 0, 1] : List ℤ) →
        B ^ 2 ≤ (x₀ - (y₀ + 50000 * (a : ℝ))) ^ 2 + (x₁ - (y₁ + 50000 * (b : ℝ))) ^ 2) →
      B ≤ periodicTorusDist 50000 !₂[x₀, x₁] !₂[y₀, y₁] := by
    intro x₀ x₁ y₀ y₁ B hB hsq
    have hdist : ∀ a b : ℤ, a ∈ ([-1, 0, 1] : List ℤ) → b ∈ ([-1, 0, 1] : List ℤ) →
        B ≤ dist (!₂[x₀, x₁] : EuclideanSpace ℝ (Fin 2))
          (!₂[y₀, y₁] + WithLp.toLp 2 ![50000 * (a : ℝ), 50000 * (b : ℝ)]) := by
      intro a b ha hb
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      refine Real.le_sqrt_of_sq_le ?_
      change B ^ 2 ≤ |x₀ - (y₀ + 50000 * (a : ℝ))| ^ 2 + |x₁ - (y₁ + 50000 * (b : ℝ))| ^ 2
      simpa [sq_abs] using hsq a b ha hb
    rw [periodicTorusDist_def]
    refine le_foldl_min _ _ _ _ ?_ ?_
    · convert hdist 0 0 (by simp) (by simp) using 2
      ext i; fin_cases i <;> simp
    · intro sh hsh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
      rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hdist _ _ (by simp) (by simp)
  have h1 : isolatedThreshold 1000 2500 <
      periodicTorusDist 50000 !₂[40000, 40000] !₂[15000, 15000] := by
    have hthr : isolatedThreshold 1000 2500 < 10000 := by rw [isolatedThreshold_def]; nlinarith
    refine hthr.trans_le (hfold_ge 40000 40000 15000 15000 10000 (by norm_num) ?_)
    intro a b ha hb
    rcases by simpa using ha with rfl | rfl | rfl <;>
      rcases by simpa using hb with rfl | rfl | rfl <;> norm_num
  have h2 : isolatedThreshold 1000 1510 <
      periodicTorusDist 50000 !₂[40000, 40000] !₂[16000, 15000] := by
    have hthr : isolatedThreshold 1000 1510 < 10000 := by rw [isolatedThreshold_def]; nlinarith
    refine hthr.trans_le (hfold_ge 40000 40000 16000 15000 10000 (by norm_num) ?_)
    intro a b ha hb
    rcases by simpa using ha with rfl | rfl | rfl <;>
      rcases by simpa using hb with rfl | rfl | rfl <;> norm_num
  exact ⟨h1, h2⟩

/-! ### 2. Bridge to Canonical `EuclideanGeometry.PeriodicTorus` -/

/-- Canonical quotient position of a floe particle in the flat periodic torus
`EuclideanGeometry.PeriodicTorus (Fin 2) domainLen`. -/
noncomputable def torusFloePos (domainLen : ℝ) (p : FloeParticle) :
    EuclideanGeometry.PeriodicTorus (Fin 2) domainLen :=
  EuclideanGeometry.periodicTorusMk domainLen p.state.pos

theorem torusFloePos_def (domainLen : ℝ) (p : FloeParticle) :
    torusFloePos domainLen p = EuclideanGeometry.periodicTorusMk domainLen p.state.pos := by rfl

/-- Canonical quotient metric distance between two floe particles on
`EuclideanGeometry.PeriodicTorus (Fin 2) domainLen`. -/
noncomputable def torusFloeDist (domainLen : ℝ) (p₁ p₂ : FloeParticle) : ℝ :=
  dist (torusFloePos domainLen p₁) (torusFloePos domainLen p₂)

theorem torusFloeDist_def (domainLen : ℝ) (p₁ p₂ : FloeParticle) :
    torusFloeDist domainLen p₁ p₂ =
      dist (torusFloePos domainLen p₁) (torusFloePos domainLen p₂) := by rfl

theorem torusFloeDist_symm (domainLen : ℝ) (p₁ p₂ : FloeParticle) :
    torusFloeDist domainLen p₁ p₂ = torusFloeDist domainLen p₂ p₁ :=
  dist_comm _ _

theorem torusFloeDist_nonneg (domainLen : ℝ) (p₁ p₂ : FloeParticle) :
    0 ≤ torusFloeDist domainLen p₁ p₂ :=
  dist_nonneg

theorem torusFloeDist_self (domainLen : ℝ) (p : FloeParticle) :
    torusFloeDist domainLen p p = 0 :=
  dist_self (torusFloePos domainLen p)

theorem torusFloeDist_triangle (domainLen : ℝ) (p₁ p₂ p₃ : FloeParticle) :
    torusFloeDist domainLen p₁ p₃ ≤
      torusFloeDist domainLen p₁ p₂ + torusFloeDist domainLen p₂ p₃ :=
  dist_triangle _ _ _

private lemma periodicTorusMk_add_period_shift (domainLen : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (a b : ℤ) :
    EuclideanGeometry.periodicTorusMk domainLen
        (y + WithLp.toLp 2 ![domainLen * (a : ℝ), domainLen * (b : ℝ)]) =
      EuclideanGeometry.periodicTorusMk domainLen y := by
  ext j
  fin_cases j
  · simp only [EuclideanGeometry.periodicTorusMk_apply, PiLp.add_apply, AddCircle.coe_add]
    change (y.ofLp 0 : AddCircle domainLen) + ((domainLen * (a : ℝ) : ℝ) : AddCircle domainLen) =
      (y.ofLp 0 : AddCircle domainLen)
    rw [mul_comm domainLen (a : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero, add_zero]
  · simp only [EuclideanGeometry.periodicTorusMk_apply, PiLp.add_apply, AddCircle.coe_add]
    change (y.ofLp 1 : AddCircle domainLen) + ((domainLen * (b : ℝ) : ℝ) : AddCircle domainLen) =
      (y.ofLp 1 : AddCircle domainLen)
    rw [mul_comm domainLen (b : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero, add_zero]

/-- On `[0, domainLen)^2`, the 9-shift minimum `periodicTorusDist` equals the canonical quotient
metric on `EuclideanGeometry.PeriodicTorus (Fin 2) domainLen`. -/
theorem periodicTorusDist_eq_dist_periodicTorusMk {domainLen : ℝ} (hL : 0 < domainLen)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j : Fin 2, 0 ≤ x j ∧ x j < domainLen)
    (hy : ∀ j : Fin 2, 0 ≤ y j ∧ y j < domainLen) :
    periodicTorusDist domainLen x y =
      dist (EuclideanGeometry.periodicTorusMk domainLen x)
        (EuclideanGeometry.periodicTorusMk domainLen y) := by
  refine le_antisymm ?_ ?_
  · let m : Fin 2 → ℤ := fun j ↦
      if x j - y j < -domainLen / 2 then -1 else if domainLen / 2 < x j - y j then 1 else 0
    have hm_mem : ∀ j : Fin 2, m j = -1 ∨ m j = 0 ∨ m j = 1 := by
      intro j; dsimp [m]; split_ifs <;> omega
    have hmem : (m 0, m 1) ∈ ([(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1),
        (1, 0), (1, 1)] : List (ℤ × ℤ)) := by
      rcases hm_mem 0 with h0 | h0 | h0 <;> rcases hm_mem 1 with h1 | h1 | h1 <;> simp [h0, h1]
    let y' : EuclideanSpace ℝ (Fin 2) :=
      y + WithLp.toLp 2 ![domainLen * (m 0 : ℝ), domainLen * (m 1 : ℝ)]
    have hy'_abs : ∀ j : Fin 2, |x j - y' j| ≤ domainLen / 2 := by
      intro j
      have hxj := hx j
      have hyj := hy j
      have hy'j : y' j = y j + domainLen * (m j : ℝ) := by
        fin_cases j <;> simp [y']
      rw [hy'j]
      dsimp [m]
      split_ifs with hlt hgt
      · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
        rw [abs_le]
        constructor <;> linarith
      · simp only [Int.cast_one, mul_one]
        rw [abs_le]
        constructor <;> linarith
      · simp only [Int.cast_zero, mul_zero, add_zero]
        rw [abs_le]
        constructor <;> linarith
    have : Fact (0 < domainLen) := ⟨hL⟩
    have hdist_eq :
        dist (EuclideanGeometry.periodicTorusMk domainLen x)
            (EuclideanGeometry.periodicTorusMk domainLen y') = dist x y' :=
      EuclideanGeometry.dist_periodicTorusMk_eq_of_abs_le hy'_abs
    have hmk_eq :
        EuclideanGeometry.periodicTorusMk domainLen y' =
          EuclideanGeometry.periodicTorusMk domainLen y :=
      periodicTorusMk_add_period_shift domainLen y (m 0) (m 1)
    rw [← hmk_eq, hdist_eq]
    exact periodicTorusDist_le_of_mem_shifts hmem
  · rw [periodicTorusDist_def]
    refine le_foldl_min
      (fun sh : ℤ × ℤ ↦ dist x (y + WithLp.toLp 2 ![domainLen * sh.1, domainLen * sh.2]))
      [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]
      (dist x y) _ (EuclideanGeometry.dist_periodicTorusMk_le domainLen x y) ?_
    intro sh _
    rw [← periodicTorusMk_add_period_shift domainLen y sh.1 sh.2]
    exact EuclideanGeometry.dist_periodicTorusMk_le domainLen x _

/-- Triangle inequality for `periodicTorusDist` on `[0, domainLen)^2`, inherited from the canonical
quotient metric on `EuclideanGeometry.PeriodicTorus (Fin 2) domainLen`. -/
theorem periodicTorusDist_triangle {domainLen : ℝ} (hL : 0 < domainLen)
    {x y z : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j : Fin 2, 0 ≤ x j ∧ x j < domainLen)
    (hy : ∀ j : Fin 2, 0 ≤ y j ∧ y j < domainLen)
    (hz : ∀ j : Fin 2, 0 ≤ z j ∧ z j < domainLen) :
    periodicTorusDist domainLen x z ≤
      periodicTorusDist domainLen x y + periodicTorusDist domainLen y z := by
  rw [periodicTorusDist_eq_dist_periodicTorusMk hL hx hz,
    periodicTorusDist_eq_dist_periodicTorusMk hL hx hy,
    periodicTorusDist_eq_dist_periodicTorusMk hL hy hz]
  exact dist_triangle _ _ _

/-- Equivalence between `torusFloeDist` and `periodicTorusDist` on `[0, domainLen)^2`. -/
theorem torusFloeDist_eq_periodicTorusDist {domainLen : ℝ} (hL : 0 < domainLen)
    {p₁ p₂ : FloeParticle}
    (hp₁ : ∀ j : Fin 2, 0 ≤ p₁.state.pos j ∧ p₁.state.pos j < domainLen)
    (hp₂ : ∀ j : Fin 2, 0 ≤ p₂.state.pos j ∧ p₂.state.pos j < domainLen) :
    torusFloeDist domainLen p₁ p₂ =
      periodicTorusDist domainLen p₁.state.pos p₂.state.pos := by
  rw [torusFloeDist_def, torusFloePos_def, torusFloePos_def,
    periodicTorusDist_eq_dist_periodicTorusMk hL hp₁ hp₂]

end Papers.arxiv_2105_13569
