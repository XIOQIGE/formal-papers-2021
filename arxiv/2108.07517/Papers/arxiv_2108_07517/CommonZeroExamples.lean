module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinaki Prasad Kar, Priyabrat Gochhayat,
   "Zeros of quasi-orthogonal q-Laguerre polynomials", arXiv:2108.07517,
   https://arxiv.org/abs/2108.07517, DOI: https://doi.org/10.1016/j.jmaa.2021.125605. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07517.Defs
public import Papers.arxiv_2108_07517.Polynomials
public import Papers.arxiv_2108_07517.Zeros
public import Papers.arxiv_2108_07517.Interlacing
public import Papers.arxiv_2108_07517.CommonZeros

/-!
# Numerical Common-Zero Witnesses and Examples for $q$-Laguerre Polynomials

Verified fixed-point integer interval evaluator `Ivl` at scale `2 ^ 160` with Taylor bounds for
`Real.log` and `Real.exp`, small-degree non-vacuity witnesses for Theorems 8–9
(`n = 9, q = 49 / 50` and `n = 4, q = 1 / 2`), and Examples 1–2 (``, ``,
`main.tex:575-587`) of Kar and Gochhayat, "Zeros of quasi-orthogonal $q$-Laguerre polynomials"
(`arXiv:2108.07517v1`). All proofs are under standard Lean axioms.

## Source correspondence & errata

- `main.tex:506-536` (``): `monicQLaguerre_nst1_witness`.
- `main.tex:538-573` (``): `monicQLaguerre_nst2_witness`.
- `main.tex:575-587` (``, ``): `monicQLaguerre_ex1_approx_neg`,
  `monicQLaguerre_ex1`, `monicQLaguerre_ex2`. In Example 1 (`q = 0.997, n = 26`), the printed
  `\delta = -1.121695` is rounded (evaluation at `-1121695 / 1000000` is strictly negative, and
  an exact common-zero parameter lies in `(-1.12175, -1.121695)`); in Example 2 (`q = 0.94`,
  `n = 26`), `-1.92598` is rounded and the exact common-zero parameter lies in
  `(-1.92599, -1.92598)`.
-/

public section

namespace Papers.arxiv_2108_07517

open Polynomial

private lemma z_mono (n : ℕ) {δ q : ℝ} (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {i j : Fin n} (h : i.val ≤ j.val) : monicQLaguerreZero n δ q i ≤ monicQLaguerreZero n δ q j :=
  (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁).monotone h

/-! ### Fixed-point integer interval evaluator (`Ivl`) and Taylor bounds -/

/-- Fixed-point precision exponent `160` (`precScale = 2 ^ 160`). -/
@[expose] def precShift : ℕ := 160
/-- Integer fixed-point scale `2 ^ 160`. -/
@[expose] def precScaleInt : ℤ := (2 : ℤ) ^ 160
/-- Real fixed-point scale `(2 : ℝ) ^ 160`. -/
@[expose] noncomputable def precScale : ℝ := (2 : ℝ) ^ (160 : ℕ)
/-- Closed fixed-point rational interval `[lo / 2 ^ 160, hi / 2 ^ 160]`. -/
abbrev Ivl : Type := ℤ × ℤ
/-- Membership `x ∈ [I.1 / 2 ^ 160, I.2 / 2 ^ 160]` of a real number `x` in `I : Ivl`. -/
@[expose] def MemIvl (x : ℝ) (I : Ivl) : Prop :=
  (I.1 : ℝ) / precScale ≤ x ∧ x ≤ (I.2 : ℝ) / precScale

theorem memIvl_def (x : ℝ) (I : Ivl) :
    MemIvl x I = ((I.1 : ℝ) / precScale ≤ x ∧ x ≤ (I.2 : ℝ) / precScale) := rfl
@[simp] theorem memIvl_iff (x : ℝ) (I : Ivl) :
    MemIvl x I ↔ (I.1 : ℝ) / precScale ≤ x ∧ x ≤ (I.2 : ℝ) / precScale := Iff.rfl

local infix:50 " ∈ᵥ " => MemIvl

section IntervalEvaluator

private lemma precScale_pos : (0 : ℝ) < precScale := by rw [precScale]; positivity
private lemma precScaleInt_pos : (0 : ℤ) < precScaleInt := by decide
private lemma cast_precScaleInt : (precScaleInt : ℝ) = precScale := by
  norm_num [precScaleInt, precScale]
private def flDiv (x y : ℤ) : ℤ := x / y
private def clDiv (x y : ℤ) : ℤ := -((-x) / y)

private lemma flDiv_mul_le {x y : ℤ} (hy : 0 < y) : (flDiv x y : ℝ) * y ≤ x := by
  have hR : ((y * (x / y) : ℤ) : ℝ) ≤ x := Int.cast_le.mpr
    (by have := Int.mul_ediv_add_emod x y; have := Int.emod_nonneg x hy.ne'; linarith)
  push_cast at hR; simpa [flDiv, mul_comm] using hR
private lemma le_clDiv_mul {x y : ℤ} (hy : 0 < y) : (x : ℝ) ≤ (clDiv x y : ℝ) * y := by
  have hR : ((y * ((-x) / y) : ℤ) : ℝ) ≤ (-x : ℤ) := Int.cast_le.mpr
    (by have := Int.mul_ediv_add_emod (-x) y; have := Int.emod_nonneg (-x) hy.ne'; linarith)
  push_cast at hR; simp only [clDiv, Int.cast_neg]; linarith
private lemma flDiv_le_div {x y : ℤ} (hy : 0 < y) : (flDiv x y : ℝ) ≤ (x : ℝ) / y :=
  (le_div_iff₀ (Int.cast_pos.mpr hy)).mpr (flDiv_mul_le hy)
private lemma div_le_clDiv {x y : ℤ} (hy : 0 < y) : (x : ℝ) / y ≤ clDiv x y :=
  (div_le_iff₀ (Int.cast_pos.mpr hy)).mpr (le_clDiv_mul hy)
private lemma fl_div_cast (a b : ℤ) (hb : 0 < b) :
    (flDiv (a * precScaleInt) b : ℝ) ≤ a * precScale / b := by
  simpa [Int.cast_mul, cast_precScaleInt] using flDiv_le_div (x := a * precScaleInt) hb
private lemma cl_div_cast (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) * precScale / b ≤ clDiv (a * precScaleInt) b := by
  simpa [Int.cast_mul, cast_precScaleInt] using div_le_clDiv (x := a * precScaleInt) hb

private lemma mul_const_mem_minmax {c₁ c₂ c y : ℝ} (hc : c₁ ≤ c ∧ c ≤ c₂) :
    min (c₁ * y) (c₂ * y) ≤ c * y ∧ c * y ≤ max (c₁ * y) (c₂ * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hc.1 hy),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hc.2 hy)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hc.2 hy),
      le_max_of_le_left (mul_le_mul_of_nonpos_right hc.1 hy)⟩
private lemma const_mul_mem_minmax {c b₁ b₂ v : ℝ} (hv : b₁ ≤ v ∧ v ≤ b₂) :
    min (c * b₁) (c * b₂) ≤ c * v ∧ c * v ≤ max (c * b₁) (c * b₂) := by
  simpa only [mul_comm c] using mul_const_mem_minmax (y := c) hv
private lemma const_div_mem_minmax {c b₁ b₂ v : ℝ} (hb₁ : 0 < b₁) (hv : b₁ ≤ v ∧ v ≤ b₂) :
    min (c / b₁) (c / b₂) ≤ c / v ∧ c / v ≤ max (c / b₁) (c / b₂) := by
  simpa only [div_eq_mul_inv, min_comm, max_comm] using const_mul_mem_minmax (c := c)
    ⟨inv_anti₀ (hb₁.trans_le hv.1) hv.2, inv_anti₀ hb₁ hv.1⟩
private lemma memIvl_scaled {x : ℝ} {a : Ivl} (hx : x ∈ᵥ a) :
    (a.1 : ℝ) ≤ x * precScale ∧ x * precScale ≤ a.2 :=
  ⟨(div_le_iff₀ precScale_pos).mp ((memIvl_iff _ _).mp hx).1,
    (le_div_iff₀ precScale_pos).mp ((memIvl_iff _ _).mp hx).2⟩

/-- Point interval `[1, 1]` in `Ivl`. -/ def ivlOne : Ivl := (precScaleInt, precScaleInt)
/-- Point interval `[k, k]` in `Ivl`. -/
def ivlOfInt (k : ℤ) : Ivl := (k * precScaleInt, k * precScaleInt)
/-- Interval enclosure of the rational number `p / q` (`0 < q`). -/
def ivlOfRat (p q : ℤ) : Ivl :=
  if 0 < q then (flDiv (p * precScaleInt) q, clDiv (p * precScaleInt) q) else (0, 0)
/-- Interval addition. -/ def ivlAdd (a b : Ivl) : Ivl := (a.1 + b.1, a.2 + b.2)
/-- Interval negation. -/ def ivlNeg (a : Ivl) : Ivl := (-a.2, -a.1)
/-- Interval subtraction. -/ def ivlSub (a b : Ivl) : Ivl := (a.1 - b.2, a.2 - b.1)
/-- Interval expansion by `e / precScale` on both sides. -/
def ivlExpand (a : Ivl) (e : ℤ) : Ivl := (a.1 - e, a.2 + e)
/-- Interval multiplication rounded outward at scale `precScaleInt`. -/
def ivlMul (a b : Ivl) : Ivl :=
  let p1 := a.1 * b.1; let p2 := a.1 * b.2; let p3 := a.2 * b.1; let p4 := a.2 * b.2
  (flDiv (min (min p1 p2) (min p3 p4)) precScaleInt,
   clDiv (max (max p1 p2) (max p3 p4)) precScaleInt)
/-- Interval division rounded outward at scale `precScaleInt` (requires `0 < b.1`). -/
def ivlDiv (a b : Ivl) : Ivl :=
  if 0 < b.1 then
    let q1 := flDiv (a.1 * precScaleInt) b.1; let q2 := flDiv (a.1 * precScaleInt) b.2
    let q3 := flDiv (a.2 * precScaleInt) b.1; let q4 := flDiv (a.2 * precScaleInt) b.2
    let r1 := clDiv (a.1 * precScaleInt) b.1; let r2 := clDiv (a.1 * precScaleInt) b.2
    let r3 := clDiv (a.2 * precScaleInt) b.1; let r4 := clDiv (a.2 * precScaleInt) b.2
    (min (min q1 q2) (min q3 q4), max (max r1 r2) (max r3 r4))
  else (0, 0)
private def ivlPowAux : ℕ → Ivl → ℕ → Ivl
  | _, _, 0 => ivlOne | 0, _, _ + 1 => ivlOne
  | fuel + 1, a, m + 1 =>
    if (m + 1) % 2 = 0 then let h := ivlPowAux fuel a ((m + 1) / 2); ivlMul h h
    else ivlMul a (ivlPowAux fuel a m)
/-- Interval natural power via binary exponentiation. -/
def ivlPow (a : Ivl) (n : ℕ) : Ivl := ivlPowAux n a n

theorem ivlOne_sound : (1 : ℝ) ∈ᵥ ivlOne := by
  simp [memIvl_iff, ivlOne, cast_precScaleInt, div_self precScale_pos.ne']
theorem ivlOfInt_sound (k : ℤ) : (k : ℝ) ∈ᵥ ivlOfInt k := by
  simp [memIvl_iff, ivlOfInt, cast_precScaleInt, mul_div_cancel_right₀ _ precScale_pos.ne']
theorem ivlOfRat_sound {p q : ℤ} (hq : 0 < q) : ((p : ℝ) / q) ∈ᵥ ivlOfRat p q := by
  rw [memIvl_iff]; simp only [ivlOfRat, hq, ↓reduceIte]
  have hlo := flDiv_mul_le (x := p * precScaleInt) hq
  have hhi := le_clDiv_mul (x := p * precScaleInt) hq
  push_cast at hlo hhi; rw [cast_precScaleInt] at hlo hhi
  exact ⟨(div_le_div_iff₀ precScale_pos (Int.cast_pos.mpr hq)).mpr hlo,
    (div_le_div_iff₀ (Int.cast_pos.mpr hq) precScale_pos).mpr hhi⟩
theorem ivlAdd_sound {x y : ℝ} {a b : Ivl} (hx : x ∈ᵥ a) (hy : y ∈ᵥ b) : x + y ∈ᵥ ivlAdd a b := by
  rw [memIvl_iff] at hx hy ⊢; simp only [ivlAdd, Int.cast_add, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
theorem ivlNeg_sound {x : ℝ} {a : Ivl} (hx : x ∈ᵥ a) : -x ∈ᵥ ivlNeg a := by
  rw [memIvl_iff] at hx ⊢; simp only [ivlNeg, Int.cast_neg, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
theorem ivlSub_sound {x y : ℝ} {a b : Ivl} (hx : x ∈ᵥ a) (hy : y ∈ᵥ b) : x - y ∈ᵥ ivlSub a b := by
  rw [memIvl_iff] at hx hy ⊢; simp only [ivlSub, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩
theorem ivlExpand_sound {x y : ℝ} {a : Ivl} {e : ℤ} (hy : y ∈ᵥ a)
    (hxy : |x - y| ≤ (e : ℝ) / precScale) : x ∈ᵥ ivlExpand a e := by
  rw [memIvl_iff] at hy ⊢; simp only [ivlExpand, Int.cast_sub, Int.cast_add, sub_div, add_div]
  rcases abs_le.mp hxy with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
theorem ivlMul_sound {x y : ℝ} {a b : Ivl} (hx : x ∈ᵥ a) (hy : y ∈ᵥ b) : x * y ∈ᵥ ivlMul a b := by
  rw [memIvl_iff]; have hS := precScale_pos
  have hu := memIvl_scaled hx; have hv := memIvl_scaled hy
  have hm := const_mul_mem_minmax (c := x * precScale) hv
  have h1 := mul_const_mem_minmax (y := (b.1 : ℝ)) hu
  have h2 := mul_const_mem_minmax (y := (b.2 : ℝ)) hu
  have hlo : ((ivlMul a b).1 : ℝ) ≤
      min (min (a.1 * b.1 : ℝ) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) / precScale := by
    have h := flDiv_le_div (x := min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)))
      precScaleInt_pos
    push_cast at h; rwa [cast_precScaleInt] at h
  have hhi : max (max (a.1 * b.1 : ℝ) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) / precScale ≤
      (ivlMul a b).2 := by
    have h := div_le_clDiv (x := max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))
      precScaleInt_pos
    push_cast at h; rwa [cast_precScaleInt] at h
  rw [show x * y = ((x * precScale) * (y * precScale) / precScale) / precScale by
    field_simp [hS.ne']]
  refine ⟨div_le_div_of_nonneg_right (hlo.trans (div_le_div_of_nonneg_right ?_ hS.le)) hS.le,
    div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right ?_ hS.le).trans hhi) hS.le⟩
  · exact (le_min ((min_le_min (min_le_left _ _) (min_le_left _ _)).trans h1.1)
      ((min_le_min (min_le_right _ _) (min_le_right _ _)).trans h2.1)).trans hm.1
  · exact hm.2.trans (max_le (h1.2.trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
      (h2.2.trans (max_le_max (le_max_right _ _) (le_max_right _ _))))
theorem ivlDiv_sound {x y : ℝ} {a b : Ivl} (hx : x ∈ᵥ a) (hy : y ∈ᵥ b) (hb : 0 < b.1) :
    x / y ∈ᵥ ivlDiv a b := by
  rw [memIvl_iff]; simp only [ivlDiv, hb, ↓reduceIte]; have hS := precScale_pos
  have hb1 : (0 : ℝ) < b.1 := Int.cast_pos.mpr hb
  have hu := memIvl_scaled hx; have hv := memIvl_scaled hy
  have hb2 : 0 < b.2 := Int.cast_pos.mp (hb1.trans_le (hv.1.trans hv.2))
  have hm := const_div_mem_minmax (c := x * precScale * precScale) hb1 hv
  have h1 := mul_const_mem_minmax (y := precScale / b.1) hu
  have h2 := mul_const_mem_minmax (y := precScale / b.2) hu
  simp only [← mul_div_assoc] at h1 h2 hm
  rw [show x / y = (x * precScale * precScale / (y * precScale)) / precScale by
    field_simp [hS.ne', (hb1.trans_le hv.1).ne']]
  refine ⟨div_le_div_of_nonneg_right ?_ hS.le, div_le_div_of_nonneg_right ?_ hS.le⟩ <;> push_cast
  · exact (min_le_min (min_le_min (fl_div_cast _ _ hb) (fl_div_cast _ _ hb2))
      (min_le_min (fl_div_cast _ _ hb) (fl_div_cast _ _ hb2))).trans ((le_min
        ((min_le_min (min_le_left _ _) (min_le_left _ _)).trans h1.1)
        ((min_le_min (min_le_right _ _) (min_le_right _ _)).trans h2.1)).trans hm.1)
  · exact (hm.2.trans (max_le (h1.2.trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
      (h2.2.trans (max_le_max (le_max_right _ _) (le_max_right _ _))))).trans (max_le_max
        (max_le_max (cl_div_cast _ _ hb) (cl_div_cast _ _ hb2))
        (max_le_max (cl_div_cast _ _ hb) (cl_div_cast _ _ hb2)))
private lemma ivlPowAux_sound {x : ℝ} {a : Ivl} (hx : x ∈ᵥ a) :
    ∀ fuel n : ℕ, n ≤ fuel → x ^ n ∈ᵥ ivlPowAux fuel a n
  | _, 0, _ => by simpa [ivlPowAux] using ivlOne_sound
  | 0, _ + 1, h => by omega
  | fuel + 1, m + 1, h => by
    simp only [ivlPowAux]; split_ifs
    · have ih := ivlPowAux_sound hx fuel ((m + 1) / 2) (by omega)
      simpa only [← pow_add, show (m + 1) / 2 + (m + 1) / 2 = m + 1 by omega] using
        ivlMul_sound ih ih
    · rw [pow_succ']; exact ivlMul_sound hx (ivlPowAux_sound hx fuel m (by omega))
theorem ivlPow_sound {x : ℝ} {a : Ivl} (hx : x ∈ᵥ a) (n : ℕ) : x ^ n ∈ᵥ ivlPow a n :=
  ivlPowAux_sound hx n n le_rfl

private def recAGen (n : ℕ) (u : Ivl) (qp : ℕ → Ivl) : Ivl :=
  ivlDiv (ivlAdd (ivlSub ivlOne (qp n))
    (ivlMul (qp 1) (ivlSub ivlOne (ivlMul u (qp (n - 1)))))) (ivlMul u (qp (2 * n - 1)))
private def recBGen (n : ℕ) (u : Ivl) (qp : ℕ → Ivl) : Ivl :=
  ivlDiv (ivlMul (ivlSub ivlOne (qp (n - 1))) (ivlSub ivlOne (ivlMul u (qp (n - 1)))))
    (ivlMul (ivlMul u u) (qp (4 * n - 5)))
private def paramCGen (n : ℕ) (u : Ivl) (qp : ℕ → Ivl) : Ivl :=
  ivlDiv (ivlNeg (ivlSub ivlOne (ivlMul u (qp 1)))) (ivlMul u (qp (n + 1)))

/-- Denominator interval for `recAIvl n u q`. -/
def recADenIvl (n : ℕ) (u q : Ivl) : Ivl := ivlMul u (ivlPow q (2 * n - 1))
/-- Interval evaluator for `qLaguerreRecA n δ q` (`2 ≤ n`). -/
def recAIvl (n : ℕ) (u q : Ivl) : Ivl := recAGen n u (ivlPow q)
/-- Denominator interval for `recBIvl n u q`. -/
def recBDenIvl (n : ℕ) (u q : Ivl) : Ivl := ivlMul (ivlMul u u) (ivlPow q (4 * n - 5))
/-- Interval evaluator for `qLaguerreRecB n δ q` (`2 ≤ n`). -/
def recBIvl (n : ℕ) (u q : Ivl) : Ivl := recBGen n u (ivlPow q)
/-- Denominator interval for `paramCIvl n u q`. -/
def paramCDenIvl (n : ℕ) (u q : Ivl) : Ivl := ivlMul u (ivlPow q (n + 1))
/-- Interval evaluator for `qLaguerreParamC n δ q`. -/
def paramCIvl (n : ℕ) (u q : Ivl) : Ivl := paramCGen n u (ivlPow q)

private def evalQLaguerrePairIvl (u q z : Ivl) : ℕ → Ivl × Ivl
  | 0 => (ivlOne, ivlSub z (ivlDiv (ivlSub ivlOne (ivlMul u q)) (ivlMul u q)))
  | m + 1 => let p := evalQLaguerrePairIvl u q z m
    (p.2, ivlSub (ivlMul (ivlSub z (recAIvl (m + 2) u q)) p.2) (ivlMul (recBIvl (m + 2) u q) p.1))
/-- Interval evaluator for `(monicQLaguerre n δ q).eval z`. -/
def evalQLaguerreIvl (n : ℕ) (u q z : Ivl) : Ivl :=
  match n with | 0 => ivlOne | m + 1 => (evalQLaguerrePairIvl u q z m).2
private def validQLaguerreStepIvl (u q : Ivl) : ℕ → Bool
  | 0 => 0 < (ivlMul u q).1
  | m + 1 => validQLaguerreStepIvl u q m &&
      0 < (recADenIvl (m + 2) u q).1 && 0 < (recBDenIvl (m + 2) u q).1
/-- Computable denominator-positivity certificate for `evalQLaguerreIvl n u q z`. -/
def validQLaguerreIvl (n : ℕ) (u q : Ivl) : Bool :=
  match n with | 0 => true | m + 1 => validQLaguerreStepIvl u q m

private lemma rpow_add_nat_sub {q δ u : ℝ} (hq : 0 < q) (hqu : q ^ δ = u) {a b : ℕ}
    (hab : b ≤ a) : q ^ (δ + a - b) = u * q ^ (a - b) := by
  rw [show δ + a - b = δ + ((a - b : ℕ) : ℝ) by rw [Nat.cast_sub hab]; ring,
    Real.rpow_add hq, Real.rpow_natCast, hqu]
private lemma recAGen_sound {n : ℕ} (hn : 2 ≤ n) {δ q u : ℝ} {uI : Ivl} {qp : ℕ → Ivl}
    (hq : 0 < q) (hqu : q ^ δ = u) (hu : u ∈ᵥ uI) (hqp : ∀ k, q ^ k ∈ᵥ qp k)
    (hden : 0 < (ivlMul uI (qp (2 * n - 1))).1) : qLaguerreRecA n δ q ∈ᵥ recAGen n uI qp := by
  rw [qLaguerreRecA_def, show q ^ (δ + n - 1) = u * q ^ (n - 1) by
      simpa using rpow_add_nat_sub hq hqu (b := 1) (by omega),
    show q ^ (δ + 2 * n - 1) = u * q ^ (2 * n - 1) by
      simpa [Nat.cast_mul] using rpow_add_nat_sub hq hqu (a := 2 * n) (b := 1) (by omega)]
  exact ivlDiv_sound (ivlAdd_sound (ivlSub_sound ivlOne_sound (hqp n)) (ivlMul_sound
    (by simpa using hqp 1) (ivlSub_sound ivlOne_sound (ivlMul_sound hu (hqp (n - 1))))))
    (ivlMul_sound hu (hqp (2 * n - 1))) hden
private lemma recBGen_sound {n : ℕ} (hn : 2 ≤ n) {δ q u : ℝ} {uI : Ivl} {qp : ℕ → Ivl}
    (hq : 0 < q) (hqu : q ^ δ = u) (hu : u ∈ᵥ uI) (hqp : ∀ k, q ^ k ∈ᵥ qp k)
    (hden : 0 < (ivlMul (ivlMul uI uI) (qp (4 * n - 5))).1) :
    qLaguerreRecB n δ q ∈ᵥ recBGen n uI qp := by
  rw [qLaguerreRecB_def, show q ^ (δ + n - 1) = u * q ^ (n - 1) by
      simpa using rpow_add_nat_sub hq hqu (b := 1) (by omega),
    show q ^ (2 * δ + 4 * n - 5) = (u * u) * q ^ (4 * n - 5) by
      rw [show 2 * δ + 4 * n - 5 = (δ + δ) + ((4 * n - 5 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 5 ≤ 4 * n)]; push_cast; ring,
        Real.rpow_add hq, Real.rpow_add hq, Real.rpow_natCast, hqu]]
  exact ivlDiv_sound (ivlMul_sound (ivlSub_sound ivlOne_sound (hqp (n - 1)))
    (ivlSub_sound ivlOne_sound (ivlMul_sound hu (hqp (n - 1)))))
    (ivlMul_sound (ivlMul_sound hu hu) (hqp (4 * n - 5))) hden
private lemma paramCGen_sound (n : ℕ) {δ q u : ℝ} {uI : Ivl} {qp : ℕ → Ivl}
    (hq : 0 < q) (hqu : q ^ δ = u) (hu : u ∈ᵥ uI) (hqp : ∀ k, q ^ k ∈ᵥ qp k)
    (hden : 0 < (ivlMul uI (qp (n + 1))).1) : qLaguerreParamC n δ q ∈ᵥ paramCGen n uI qp := by
  rw [qLaguerreParamC_def, Real.rpow_add hq, Real.rpow_one, hqu,
    show δ + n + 1 = δ + ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add hq, Real.rpow_natCast, hqu]
  exact ivlDiv_sound (ivlNeg_sound (ivlSub_sound ivlOne_sound
    (ivlMul_sound hu (by simpa using hqp 1)))) (ivlMul_sound hu (hqp (n + 1))) hden

theorem recAIvl_sound {n : ℕ} (hn : 2 ≤ n) {δ q u : ℝ} {uI qI : Ivl} (hq : 0 < q)
    (hqu : q ^ δ = u) (hu : u ∈ᵥ uI) (hqI : q ∈ᵥ qI) (hden : 0 < (recADenIvl n uI qI).1) :
    qLaguerreRecA n δ q ∈ᵥ recAIvl n uI qI := recAGen_sound hn hq hqu hu (ivlPow_sound hqI) hden
theorem recBIvl_sound {n : ℕ} (hn : 2 ≤ n) {δ q u : ℝ} {uI qI : Ivl} (hq : 0 < q)
    (hqu : q ^ δ = u) (hu : u ∈ᵥ uI) (hqI : q ∈ᵥ qI) (hden : 0 < (recBDenIvl n uI qI).1) :
    qLaguerreRecB n δ q ∈ᵥ recBIvl n uI qI := recBGen_sound hn hq hqu hu (ivlPow_sound hqI) hden
theorem paramCIvl_sound (n : ℕ) {δ q u : ℝ} {uI qI : Ivl} (hq : 0 < q) (hqu : q ^ δ = u)
    (hu : u ∈ᵥ uI) (hqI : q ∈ᵥ qI) (hden : 0 < (paramCDenIvl n uI qI).1) :
    qLaguerreParamC n δ q ∈ᵥ paramCIvl n uI qI :=
  paramCGen_sound n hq hqu hu (ivlPow_sound hqI) hden
private lemma evalQLaguerrePairIvl_sound {δ q z u : ℝ} {uI qI zI : Ivl}
    (hq : 0 < q) (hqu : q ^ δ = u) (hu : u ∈ᵥ uI) (hqI : q ∈ᵥ qI) (hz : z ∈ᵥ zI) :
    ∀ m : ℕ, validQLaguerreStepIvl uI qI m = true →
      (monicQLaguerre m δ q).eval z ∈ᵥ (evalQLaguerrePairIvl uI qI zI m).1 ∧
        (monicQLaguerre (m + 1) δ q).eval z ∈ᵥ (evalQLaguerrePairIvl uI qI zI m).2
  | 0, hval => ⟨by simpa [monicQLaguerre_zero, evalQLaguerrePairIvl] using ivlOne_sound, by
    rw [show (0 + 1 : ℕ) = 1 from rfl, monicQLaguerre_one, eval_sub, eval_X, eval_C,
      evalQLaguerrePairIvl, Real.rpow_add hq, Real.rpow_one, hqu]
    exact ivlSub_sound hz (ivlDiv_sound (ivlSub_sound ivlOne_sound (ivlMul_sound hu hqI))
      (ivlMul_sound hu hqI) (by simpa [validQLaguerreStepIvl] using hval))⟩
  | m + 1, hval => by
    simp only [validQLaguerreStepIvl, Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases evalQLaguerrePairIvl_sound hq hqu hu hqI hz m hval.1.1 with ⟨ih0, ih1⟩
    simp only [monicQLaguerre_add_two, eval_sub, eval_mul, eval_X, eval_C, evalQLaguerrePairIvl]
    exact ⟨ih1, ivlSub_sound
      (ivlMul_sound (ivlSub_sound hz (recAIvl_sound (by omega) hq hqu hu hqI hval.1.2)) ih1)
      (ivlMul_sound (recBIvl_sound (by omega) hq hqu hu hqI hval.2) ih0)⟩
theorem evalQLaguerreIvl_sound (n : ℕ) {δ q z u : ℝ} {uI qI zI : Ivl}
    (hq : 0 < q) (hqu : q ^ δ = u) (hu : u ∈ᵥ uI) (hqI : q ∈ᵥ qI) (hz : z ∈ᵥ zI)
    (hval : validQLaguerreIvl n uI qI = true) :
    (monicQLaguerre n δ q).eval z ∈ᵥ evalQLaguerreIvl n uI qI zI :=
  match n with
  | 0 => by simpa [monicQLaguerre_zero, evalQLaguerreIvl] using ivlOne_sound
  | m + 1 => (evalQLaguerrePairIvl_sound hq hqu hu hqI hz m hval).2

private lemma pos_of_memIvl_of_pos_lo {x : ℝ} {I : Ivl} (hx : x ∈ᵥ I) (hlo : 0 < I.1) : 0 < x :=
  (div_pos (Int.cast_pos.mpr hlo) precScale_pos).trans_le ((memIvl_iff x I).mp hx).1
private lemma neg_of_memIvl_of_neg_hi {x : ℝ} {I : Ivl} (hx : x ∈ᵥ I) (hhi : I.2 < 0) : x < 0 :=
  ((memIvl_iff x I).mp hx).2.trans_lt
    (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hhi) precScale_pos)

/-! ### Verified linear trace checkers for rational `q` -/

private def s2 (lo w : ℤ) : Ivl := (lo * (2 : ℤ) ^ 24, (lo + w) * (2 : ℤ) ^ 24)
private def s9 (lo w : ℤ) : Ivl := (lo * (2 : ℤ) ^ 96, (lo + w) * (2 : ℤ) ^ 96)
private def ivlSubsumes (a b : Ivl) : Bool := b.1 ≤ a.1 && a.2 ≤ b.2
private lemma memIvl_of_subsumes {x : ℝ} {a b : Ivl} (hx : x ∈ᵥ a) (h : ivlSubsumes a b = true) :
    x ∈ᵥ b := by
  simp only [ivlSubsumes, Bool.and_eq_true, decide_eq_true_eq] at h; rw [memIvl_iff] at hx ⊢
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr h.1) precScale_pos.le).trans hx.1,
    hx.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h.2) precScale_pos.le)⟩
private def qPowIvl (p d : ℤ) (k : ℕ) : Ivl := ivlOfRat (p ^ k) (d ^ k)
private lemma qPowIvl_sound {p d : ℤ} (hd : 0 < d) (k : ℕ) :
    ((p : ℝ) / d) ^ k ∈ᵥ qPowIvl p d k := by
  simpa [qPowIvl, div_pow, Int.cast_pow] using ivlOfRat_sound (p := p ^ k) (pow_pos hd k)

private def checkQLagTrace (u z : Ivl) (p d : ℤ) : ℕ → Ivl → Ivl → List Ivl → Bool
  | _, _, _, [] => true
  | m, p0, p1, p2 :: rest =>
    let qp := qPowIvl p d
    let step := ivlSub (ivlMul (ivlSub z (recAGen (m + 2) u qp)) p1)
      (ivlMul (recBGen (m + 2) u qp) p0)
    0 < (ivlMul u (qp (2 * (m + 2) - 1))).1 &&
      0 < (ivlMul (ivlMul u u) (qp (4 * (m + 2) - 5))).1 &&
      ivlSubsumes step p2 && checkQLagTrace u z p d (m + 1) p1 p2 rest
private def checkQLagCert (u z : Ivl) (p d : ℤ) (p1 : Ivl) (rest : List Ivl) : Bool :=
  let uq := ivlMul u (qPowIvl p d 1)
  0 < uq.1 && ivlSubsumes (ivlSub z (ivlDiv (ivlSub ivlOne uq) uq)) p1 &&
    checkQLagTrace u z p d 0 ivlOne p1 rest

private lemma checkQLagTrace_sound {δ z u : ℝ} {uI zI : Ivl} {p d : ℤ} (hp : 0 < p) (hd : 0 < d)
    (hqu : ((p : ℝ) / d) ^ δ = u) (hu : u ∈ᵥ uI) (hz : z ∈ᵥ zI) :
    ∀ rest : List Ivl, ∀ m : ℕ, ∀ p0 p1 : Ivl,
      (monicQLaguerre m δ ((p : ℝ) / d)).eval z ∈ᵥ p0 →
      (monicQLaguerre (m + 1) δ ((p : ℝ) / d)).eval z ∈ᵥ p1 →
      checkQLagTrace uI zI p d m p0 p1 rest = true →
      (monicQLaguerre (m + 1 + rest.length) δ ((p : ℝ) / d)).eval z ∈ᵥ rest.getLastD p1
  | [], _, _, p1, _, h1, _ => h1
  | p2 :: rest, m, p0, p1, h0, h1, hchk => by
    have hq : (0 : ℝ) < (p : ℝ) / d := div_pos (Int.cast_pos.mpr hp) (Int.cast_pos.mpr hd)
    simp only [checkQLagTrace, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have h2 : (monicQLaguerre (m + 2) δ ((p : ℝ) / d)).eval z ∈ᵥ p2 := by
      simp only [monicQLaguerre_add_two, eval_sub, eval_mul, eval_X, eval_C]
      exact memIvl_of_subsumes (ivlSub_sound (ivlMul_sound (ivlSub_sound hz
        (recAGen_sound (by omega) hq hqu hu (qPowIvl_sound hd) hchk.1.1.1)) h1)
        (ivlMul_sound (recBGen_sound (by omega) hq hqu hu (qPowIvl_sound hd) hchk.1.1.2) h0))
        hchk.1.2
    simpa only [List.length_cons, List.getLastD_cons,
      show m + 1 + (rest.length + 1) = m + 1 + 1 + rest.length by omega] using
      checkQLagTrace_sound hp hd hqu hu hz rest (m + 1) p1 p2 h1 h2 hchk.2
private lemma checkQLagCert_sound {δ z u : ℝ} {uI zI : Ivl} {p d : ℤ} {p1 : Ivl}
    {rest : List Ivl} (hp : 0 < p) (hd : 0 < d) (hqu : ((p : ℝ) / d) ^ δ = u)
    (hu : u ∈ᵥ uI) (hz : z ∈ᵥ zI) (hchk : checkQLagCert uI zI p d p1 rest = true) :
    (monicQLaguerre (rest.length + 1) δ ((p : ℝ) / d)).eval z ∈ᵥ rest.getLastD p1 := by
  simp only [checkQLagCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hq : (0 : ℝ) < (p : ℝ) / d := div_pos (Int.cast_pos.mpr hp) (Int.cast_pos.mpr hd)
  have h1' : (monicQLaguerre 1 δ ((p : ℝ) / d)).eval z ∈ᵥ p1 := by
    rw [monicQLaguerre_one, eval_sub, eval_X, eval_C, Real.rpow_add hq, Real.rpow_one, hqu]
    exact memIvl_of_subsumes (ivlSub_sound hz (ivlDiv_sound (ivlSub_sound ivlOne_sound
      (ivlMul_sound hu (by simpa using qPowIvl_sound hd 1)))
      (ivlMul_sound hu (by simpa using qPowIvl_sound hd 1)) hchk.1.1)) hchk.1.2
  simpa [add_comm] using checkQLagTrace_sound hp hd hqu hu hz rest 0 ivlOne p1
    (by simpa [monicQLaguerre_zero] using ivlOne_sound) h1' hchk.2

/-! ### Elementary Taylor interval bounds for `Real.log` and `Real.exp` -/

private def logOneSubPairIvl (xI : Ivl) : ℕ → Ivl × Ivl
  | 0 => (ivlOne, (0, 0))
  | i + 1 => let p := logOneSubPairIvl xI i; let xp := ivlMul p.1 xI
    (xp, ivlAdd p.2 (ivlDiv xp (ivlOfInt ((i + 1 : ℕ) : ℤ))))
/-- Interval enclosure for `Real.log (1 - p / d)` (`0 ≤ p < d`) via `k`-term Taylor sum. -/
def logOneSubIvl (k : ℕ) (p d : ℤ) : Ivl :=
  ivlExpand (ivlNeg (logOneSubPairIvl (ivlOfRat p d) k).2)
    (clDiv (p ^ (k + 1) * precScaleInt) (d ^ k * (d - p)))
private def expPairIvl (xI : Ivl) : ℕ → Ivl × Ivl
  | 0 => (ivlOne, (0, 0))
  | m + 1 => let p := expPairIvl xI m
    (ivlDiv (ivlMul p.1 xI) (ivlOfInt ((m + 1 : ℕ) : ℤ)), ivlAdd p.2 p.1)
/-- Interval enclosure for `Real.exp x` (`0 < k`, `|x| ≤ 1`) via `k`-term Taylor sum. -/
def expIvl (k : ℕ) (xI : Ivl) : Ivl :=
  let ax := max 0 (max (-xI.1) xI.2)
  ivlExpand (expPairIvl xI k).2 (ivlDiv (ivlMul (ivlPow (0, ax) k)
    (ivlOfInt ((k + 1 : ℕ) : ℤ))) (ivlOfInt ((k.factorial * k : ℕ) : ℤ))).2
private lemma ivlOfInt_pos_lo {m : ℕ} (hm : 0 < m) : 0 < (ivlOfInt (m : ℤ)).1 := by
  simpa [ivlOfInt] using mul_pos (Int.natCast_pos.mpr hm) precScaleInt_pos

private lemma logOneSubPairIvl_sound {x : ℝ} {xI : Ivl} (hx : x ∈ᵥ xI) :
    ∀ k : ℕ, x ^ k ∈ᵥ (logOneSubPairIvl xI k).1 ∧
      (∑ i ∈ Finset.range k, x ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) ∈ᵥ (logOneSubPairIvl xI k).2
  | 0 => ⟨by simpa [logOneSubPairIvl] using ivlOne_sound, by simp [logOneSubPairIvl, memIvl_iff]⟩
  | i + 1 => by
    rcases logOneSubPairIvl_sound hx i with ⟨ih1, ih2⟩
    rw [Finset.sum_range_succ, logOneSubPairIvl]
    have hxp : x ^ (i + 1) ∈ᵥ ivlMul (logOneSubPairIvl xI i).1 xI := by
      rw [pow_succ]; exact ivlMul_sound ih1 hx
    exact ⟨hxp, ivlAdd_sound ih2 (ivlDiv_sound hxp
      (by simpa using ivlOfInt_sound ((i + 1 : ℕ) : ℤ)) (ivlOfInt_pos_lo (Nat.succ_pos i)))⟩
theorem logOneSubIvl_sound (k : ℕ) {p d : ℤ} (hp : 0 ≤ p) (hpd : p < d) :
    Real.log (1 - (p : ℝ) / d) ∈ᵥ logOneSubIvl k p d := by
  have hd : (0 : ℤ) < d := lt_of_le_of_lt hp hpd
  have hden_pos : (0 : ℤ) < d ^ k * (d - p) := mul_pos (pow_pos hd k) (sub_pos.mpr hpd)
  have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hx_nn : 0 ≤ (p : ℝ) / d := div_nonneg (Int.cast_nonneg hp) hdR.le
  have hbound : |∑ i ∈ Finset.range k, ((p : ℝ) / d) ^ (i + 1) / ((i : ℝ) + 1) +
      Real.log (1 - (p : ℝ) / d)| ≤ ((p : ℝ) / d) ^ (k + 1) / (1 - (p : ℝ) / d) := by
    simpa [abs_of_nonneg hx_nn] using Real.abs_log_sub_add_sum_range_le (x := (p : ℝ) / d)
      (by rw [abs_of_nonneg hx_nn]; exact (div_lt_one hdR).mpr (Int.cast_lt.mpr hpd)) k
  have herr_eq : ((p : ℝ) / d) ^ (k + 1) / (1 - (p : ℝ) / d) =
      ((p ^ (k + 1) : ℤ) : ℝ) / ((d ^ k * (d - p) : ℤ) : ℝ) := by
    rw [div_pow]; push_cast; rw [pow_succ (d : ℝ) k]
    field_simp [hdR.ne', sub_ne_zero.mpr (Int.cast_lt.mpr hpd).ne']
  have hcl : ((p ^ (k + 1) : ℤ) : ℝ) * precScale ≤ (clDiv (p ^ (k + 1) * precScaleInt)
      (d ^ k * (d - p)) : ℝ) * ((d ^ k * (d - p) : ℤ) : ℝ) := by
    simpa [Int.cast_mul, cast_precScaleInt] using
      le_clDiv_mul (x := p ^ (k + 1) * precScaleInt) hden_pos
  exact ivlExpand_sound (ivlNeg_sound (logOneSubPairIvl_sound (ivlOfRat_sound hd) k).2) (by
    rw [sub_neg_eq_add, add_comm]
    simpa only [Nat.cast_add, Nat.cast_one] using hbound.trans
      (herr_eq ▸ (div_le_div_iff₀ (Int.cast_pos.mpr hden_pos) precScale_pos).mpr hcl))
private lemma expPairIvl_sound {x : ℝ} {xI : Ivl} (hx : x ∈ᵥ xI) :
    ∀ k : ℕ, (x ^ k / (k.factorial : ℝ)) ∈ᵥ (expPairIvl xI k).1 ∧
      (∑ m ∈ Finset.range k, x ^ m / (m.factorial : ℝ)) ∈ᵥ (expPairIvl xI k).2
  | 0 => ⟨by simpa [expPairIvl] using ivlOne_sound, by simp [expPairIvl, memIvl_iff]⟩
  | m + 1 => by
    rcases expPairIvl_sound hx m with ⟨ih1, ih2⟩; rw [Finset.sum_range_succ, expPairIvl]
    refine ⟨?_, ivlAdd_sound ih2 ih1⟩
    rw [show x ^ (m + 1) / ((m + 1).factorial : ℝ) =
        (x ^ m / (m.factorial : ℝ) * x) / ((m + 1 : ℕ) : ℝ) by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
        (by positivity : ((m : ℝ) + 1) ≠ 0)]]
    exact ivlDiv_sound (ivlMul_sound ih1 hx)
      (by simpa using ivlOfInt_sound ((m + 1 : ℕ) : ℤ)) (ivlOfInt_pos_lo (Nat.succ_pos m))
theorem expIvl_sound {k : ℕ} (hk : 0 < k) {x : ℝ} {xI : Ivl} (hx : x ∈ᵥ xI)
    (habs : max (-xI.1) xI.2 ≤ precScaleInt) : Real.exp x ∈ᵥ expIvl k xI := by
  let ax := max 0 (max (-xI.1) xI.2)
  have hax_mem : |x| ∈ᵥ (0, ax) := by
    rw [memIvl_iff] at hx ⊢
    refine ⟨by simp [abs_nonneg], abs_le.mpr ⟨?_, hx.2.trans (div_le_div_of_nonneg_right
      (Int.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))) precScale_pos.le)⟩⟩
    have h1 : -(ax : ℝ) ≤ xI.1 := by
      have : -xI.1 ≤ ax := (le_max_left _ _).trans (le_max_right _ _)
      simpa using Int.cast_le.mpr (show -ax ≤ xI.1 by linarith)
    rw [← neg_div]; exact (div_le_div_of_nonneg_right h1 precScale_pos.le).trans hx.1
  have hx_le_one : |x| ≤ 1 := ((memIvl_iff |x| (0, ax)).mp hax_mem).2.trans
    (by rw [div_le_one precScale_pos, ← cast_precScaleInt]
        exact Int.cast_le.mpr (max_le precScaleInt_pos.le habs))
  have herr_mem := ivlDiv_sound (ivlMul_sound (ivlPow_sound hax_mem k)
    (by simpa using ivlOfInt_sound ((k + 1 : ℕ) : ℤ)))
    (by simpa using ivlOfInt_sound ((k.factorial * k : ℕ) : ℤ))
    (ivlOfInt_pos_lo (Nat.mul_pos (Nat.factorial_pos k) hk))
  rw [← mul_div_assoc'] at herr_mem
  have hexp_b := Real.exp_bound hx_le_one hk
  rw [Nat.cast_succ] at hexp_b
  exact ivlExpand_sound (expPairIvl_sound hx k).2 (hexp_b.trans ((memIvl_iff _ _).mp herr_mem).2)

end IntervalEvaluator

/-! ### Small-`n` non-vacuity witnesses and Examples 1 and 2 -/

section WitnessesAndExamples

private lemma continuous_qLaguerreRecA (n : ℕ) {q : ℝ} (hq : 0 < q) :
    Continuous (fun δ ↦ qLaguerreRecA n δ q) := by
  simp only [qLaguerreRecA_def]
  fun_prop (disch := intro _; first | exact Or.inl hq.ne' | exact (Real.rpow_pos_of_pos hq _).ne')
private lemma continuous_qLaguerreParamC (n : ℕ) {q : ℝ} (hq : 0 < q) :
    Continuous (fun δ ↦ qLaguerreParamC n δ q) := by
  simp only [qLaguerreParamC_def]
  fun_prop (disch := intro _; first | exact Or.inl hq.ne' | exact (Real.rpow_pos_of_pos hq _).ne')
private lemma delta_mem_Ioo_of_u_mem {q u : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hu₁ : q⁻¹ < u) (hu₂ : u < q⁻¹ ^ 2) :
    -2 < Real.log u / Real.log q ∧ Real.log u / Real.log q < -1 := by
  have hl := Real.log_neg hq₀ hq₁; have h1 := Real.log_lt_log (inv_pos.mpr hq₀) hu₁
  have h2 := Real.log_lt_log ((inv_pos.mpr hq₀).trans hu₁) hu₂
  rw [Real.log_inv] at h1; rw [Real.log_pow, Real.log_inv] at h2; push_cast at h2
  exact ⟨(lt_div_iff_of_neg hl).mpr (by linarith), (div_lt_iff_of_neg hl).mpr (by linarith)⟩
private lemma rpow_log_div_log {q u : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (hu : 0 < u) :
    q ^ (Real.log u / Real.log q) = u := by
  rw [Real.rpow_def_of_pos hq₀, mul_div_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one hq₀ hq₁),
    Real.exp_log hu]
private def rpowLogIvl (k : ℕ) (p d a b : ℤ) : Ivl := ivlMul (ivlOfRat a b) (logOneSubIvl k p d)
private def rpowExpIvl (k : ℕ) (p d a b : ℤ) : Ivl := expIvl k (rpowLogIvl k p d a b)
private lemma rpow_rat_memIvl {p d a b : ℤ} (k : ℕ) (hk : 0 < k) (hp : 0 ≤ p) (hpd : p < d)
    (hb : 0 < b)
    (habs : max (-(rpowLogIvl k p d a b).1) (rpowLogIvl k p d a b).2 ≤ precScaleInt) :
    (1 - (p : ℝ) / d) ^ ((a : ℝ) / b) ∈ᵥ rpowExpIvl k p d a b := by
  have hd : (0 : ℝ) < d := Int.cast_pos.mpr (lt_of_le_of_lt hp hpd)
  rw [Real.rpow_def_of_pos (sub_pos.mpr ((div_lt_one hd).mpr (Int.cast_lt.mpr hpd))), mul_comm]
  exact expIvl_sound hk (ivlMul_sound (ivlOfRat_sound hb) (logOneSubIvl_sound k hp hpd)) habs
private lemma exists_Ioo_root_of_pos_neg {f : ℝ → ℝ} {a b δ₁ δ₂ : ℝ} (hab : δ₁ ≤ δ₂)
    (ha : a = δ₁) (hb : b = δ₂) (hf : ContinuousOn f (Set.Icc δ₁ δ₂))
    (h1 : 0 < f δ₁) (h2 : f δ₂ < 0) : ∃ δ ∈ Set.Ioo a b, f δ = 0 := by
  rcases intermediate_value_Icc' hab hf ⟨h2.le, h1.le⟩ with ⟨δ, hδI, hδ0⟩
  exact ⟨δ, ⟨ha ▸ lt_of_le_of_ne hδI.1 fun h ↦ by rw [← h] at hδ0; linarith,
    hb ▸ lt_of_le_of_ne hδI.2 fun h ↦ by rw [h] at hδ0; linarith⟩, hδ0⟩
private lemma rpow_rat_subsumes (k : ℕ) (p d a b : ℤ) {q δ : ℝ} (target : Ivl)
    (hcond : 0 < k ∧ 0 ≤ p ∧ p < d ∧ 0 < b) (hq : q = 1 - (p : ℝ) / d)
    (hδ : δ = (a : ℝ) / b)
    (habs : max (-(rpowLogIvl k p d a b).1) (rpowLogIvl k p d a b).2 ≤ precScaleInt)
    (hsub : ivlSubsumes (rpowExpIvl k p d a b) target = true) : q ^ δ ∈ᵥ target := by
  subst hq hδ
  exact memIvl_of_subsumes (rpow_rat_memIvl k hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2 habs) hsub
private lemma rpow_Icc_subsumes (k : ℕ) (p d a₁ b₁ a₂ b₂ : ℤ) {q δ : ℝ} (target : Ivl)
    (hcond : 0 < k ∧ 0 ≤ p ∧ p < d ∧ 0 < b₁ ∧ 0 < b₂) (hq : q = 1 - (p : ℝ) / d)
    (hδ : δ ∈ Set.Icc ((a₁ : ℝ) / b₁) ((a₂ : ℝ) / b₂))
    (habs₁ : max (-(rpowLogIvl k p d a₁ b₁).1) (rpowLogIvl k p d a₁ b₁).2 ≤ precScaleInt)
    (habs₂ : max (-(rpowLogIvl k p d a₂ b₂).1) (rpowLogIvl k p d a₂ b₂).2 ≤ precScaleInt)
    (hsub : ivlSubsumes ((rpowExpIvl k p d a₂ b₂).1,
      (rpowExpIvl k p d a₁ b₁).2) target = true) : q ^ δ ∈ᵥ target := by
  subst hq; have ⟨hk, hp, hpd, hb₁, hb₂⟩ := hcond
  have hd : (0 : ℝ) < d := Int.cast_pos.mpr (lt_of_le_of_lt hp hpd)
  have hq₀ : 0 < 1 - (p : ℝ) / d := sub_pos.mpr ((div_lt_one hd).mpr (Int.cast_lt.mpr hpd))
  have hq₁ : 1 - (p : ℝ) / d ≤ 1 := sub_le_self _ (div_nonneg (Int.cast_nonneg hp) hd.le)
  have hu₁ := (memIvl_iff _ _).mp (rpow_rat_memIvl k hk hp hpd hb₁ habs₁)
  have hu₂ := (memIvl_iff _ _).mp (rpow_rat_memIvl k hk hp hpd hb₂ habs₂)
  exact memIvl_of_subsumes ((memIvl_iff _ ((rpowExpIvl k p d a₂ b₂).1,
    (rpowExpIvl k p d a₁ b₁).2)).mpr
    ⟨hu₂.1.trans (Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁ hδ.2),
     (Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁ hδ.1).trans hu₁.2⟩) hsub
private lemma rat_mem_ivlOfRat {x : ℝ} (p q : ℤ) (hq : 0 < q) (hx : x = (p : ℝ) / q) :
    x ∈ᵥ ivlOfRat p q := hx ▸ ivlOfRat_sound hq
private lemma rat_qPowIvl_sound {q : ℝ} (p d : ℤ) (hd : 0 < d) (hq : q = (p : ℝ) / d) (k : ℕ) :
    q ^ k ∈ᵥ qPowIvl p d k := hq ▸ qPowIvl_sound hd k
private lemma abs_sub_lt_of_memIvl {x c r : ℝ} {I : Ivl} {a b d : ℤ} (hd : 0 < d) (hx : x ∈ᵥ I)
    (hlo : a * precScaleInt < d * I.1) (hhi : d * I.2 < b * precScaleInt)
    (h1 : (b : ℝ) / d - c ≤ r) (h2 : c - (a : ℝ) / d ≤ r) : |x - c| < r := by
  rw [memIvl_iff] at hx; have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hL : (a : ℝ) * precScale < (I.1 : ℝ) * d := by
    have h := Int.cast_lt (R := ℝ).mpr hlo; push_cast at h; rw [cast_precScaleInt] at h; linarith
  have hR : (I.2 : ℝ) * d < (b : ℝ) * precScale := by
    have h := Int.cast_lt (R := ℝ).mpr hhi; push_cast at h; rw [cast_precScaleInt] at h; linarith
  exact abs_sub_lt_iff.mpr
    ⟨by linarith [hx.2.trans_lt ((div_lt_div_iff₀ precScale_pos hdR).mpr hR)],
     by linarith [((div_lt_div_iff₀ hdR precScale_pos).mpr hL).trans_le hx.1]⟩
private lemma second_zero_lt_of_eval_pos {n : ℕ} {δ q b : ℝ} (hn : 2 ≤ n) (hδ₀ : -2 < δ)
    (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) (hb : 0 < b)
    (h0 : (monicQLaguerre n δ q).eval 0 < 0) (hbpos : 0 < (monicQLaguerre n δ q).eval b) :
    monicQLaguerreZero n δ q ⟨1, by omega⟩ < b := by
  rcases exists_root_mem_Ioo_of_eval_mul_neg hb (mul_neg_of_neg_of_pos h0 hbpos) with
    ⟨r, hrI, hrr⟩
  rcases (mem_rootsIn_Ioi_monicQLaguerre_iff (by omega) hδ₀ hδ₁ hq₀ hq₁).mp
    (mem_rootsIn_iff.mpr ⟨hrr, hrI.1⟩) with ⟨j, rfl⟩
  exact (z_mono n hδ₀ hδ₁ hq₀ hq₁ (by dsimp; omega)).trans_lt hrI.2
private lemma second_zero_le_two {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n) (hδ₀ : -2 < δ) (hδ₁ : δ < -1)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    monicQLaguerreZero n δ q ⟨1, by omega⟩ ≤ monicQLaguerreZero 2 δ q ⟨1, by omega⟩ := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; exact le_rfl
    · exact ((monicQLaguerreZero_s2t1 (by omega : 1 ≤ k) hδ₀ hδ₁ hq₀ hq₁).2.2.2 ⟨1, by omega⟩
        Nat.one_pos).1.le.trans (ih (by omega))
private lemma eval_recA_cert_mem (n : ℕ) (uI zI p1 : Ivl) (p d : ℤ) (rest : List Ivl)
    {δ q u : ℝ} (hn : rest.length + 1 = n ∧ 2 ≤ n ∧ 0 < p ∧ 0 < d) (hq : q = (p : ℝ) / d)
    (hqu : q ^ δ = u) (hu : u ∈ᵥ uI)
    (hden : 0 < (ivlMul uI (qPowIvl p d (2 * n - 1))).1)
    (hzsub : ivlSubsumes (recAGen n uI (qPowIvl p d)) zI = true)
    (hchk : checkQLagCert uI zI p d p1 rest = true) :
    (monicQLaguerre n δ q).eval (qLaguerreRecA n δ q) ∈ᵥ rest.getLastD p1 := by
  obtain ⟨rfl, h2, hp, hd⟩ := hn; subst hq
  exact checkQLagCert_sound hp hd hqu hu (memIvl_of_subsumes (recAGen_sound h2
    (div_pos (Int.cast_pos.mpr hp) (Int.cast_pos.mpr hd)) hqu hu (qPowIvl_sound hd) hden)
    hzsub) hchk
private lemma eval_paramC_cert_mem (n : ℕ) (uI zI p1 : Ivl) (p d : ℤ) (rest : List Ivl)
    {δ q u : ℝ} (hn : rest.length + 1 = n ∧ 0 < p ∧ 0 < d) (hq : q = (p : ℝ) / d)
    (hqu : q ^ δ = u) (hu : u ∈ᵥ uI) (hden : 0 < (ivlMul uI (qPowIvl p d (n + 1))).1)
    (hzsub : ivlSubsumes (paramCGen n uI (qPowIvl p d)) zI = true)
    (hchk : checkQLagCert uI zI p d p1 rest = true) :
    (monicQLaguerre n δ q).eval (qLaguerreParamC n δ q) ∈ᵥ rest.getLastD p1 := by
  obtain ⟨rfl, hp, hd⟩ := hn; subst hq
  exact checkQLagCert_sound hp hd hqu hu (memIvl_of_subsumes (paramCGen_sound _
    (div_pos (Int.cast_pos.mpr hp) (Int.cast_pos.mpr hd)) hqu hu (qPowIvl_sound hd) hden)
    hzsub) hchk

private def w1P1₁ : Ivl := s9 0x67687a305b0171ff 1
private def w1Rest₁ : List Ivl := [s9 0x25978ef687048317 1, s9 0xbf7b2aee15de052 1,
  s9 0x331845c3c9adc8d 2, s9 0xa85594a3c3f695 1, s9 0x15810b6c1c9d29 1, s9 (-0x70636d54bbf) 1,
  s9 (-0x7fedf6528775) 1, s9 0x3b9394ae2a 1]
private def w1P1₂ : Ivl := s9 0x671ec08652009aa5 1
private def w1Rest₂ : List Ivl := [s9 0x2564c20f0fd97e93 1, s9 0xbe14932d97a009f 1,
  s9 0x32a89ff5d80f609 1, s9 0xa6ff2d6b220aca 1, s9 0x157bcaea3c1751 1, s9 0xb5c99e01c8e 1,
  s9 (-0x7c24a74a4a7f) 1, s9 (-0x5eb03d9e06) 1]
private lemma w1_c1_ok : checkQLagCert (ivlOfRat 257 250)
    (recAGen 9 (ivlOfRat 257 250) (qPowIvl 49 50)) 49 50 w1P1₁ w1Rest₁ = true := by decide
private lemma w1_c2_ok : checkQLagCert (ivlOfRat 103 100)
    (recAGen 9 (ivlOfRat 103 100) (qPowIvl 49 50)) 49 50 w1P1₂ w1Rest₂ = true := by decide

/-- Small-`n` non-vacuity witness for Theorem 8 (``): for `n = 9` and `q = 49 / 50`,
there exists `δ ∈ (-2, -1)` at which `monicQLaguerre 9 δ (49 / 50)` and
`monicQLaguerre 7 δ (49 / 50)` share the common root `qLaguerreRecA 9 δ (49 / 50)` and satisfy
the full interlacing conclusion of `monicQLaguerre_nst1`. -/
theorem monicQLaguerre_nst1_witness :
    ∃ δ : ℝ, -2 < δ ∧ δ < -1 ∧
      ¬ IsCoprime (monicQLaguerre 9 δ (49 / 50)) (monicQLaguerre 7 δ (49 / 50)) ∧
      (qLaguerreRecA 9 δ (49 / 50) ∈ (monicQLaguerre 9 δ (49 / 50)).roots ∧
        qLaguerreRecA 9 δ (49 / 50) ∈ (monicQLaguerre 7 δ (49 / 50)).roots) ∧
      (∀ r, r ∈ (monicQLaguerre 9 δ (49 / 50)).roots →
        r ∈ (monicQLaguerre 7 δ (49 / 50)).roots → r = qLaguerreRecA 9 δ (49 / 50)) ∧
      (monicQLaguerreZero 9 δ (49 / 50) ⟨1, by omega⟩ < qLaguerreRecA 9 δ (49 / 50) ∧
        qLaguerreRecA 9 δ (49 / 50) < monicQLaguerreZero 9 δ (49 / 50) ⟨8, by omega⟩) ∧
      StrictInterlacesSets (rootsIn (Set.Ioi 0) (monicQLaguerre 7 δ (49 / 50)))
        ((rootsIn (Set.Ioi 0) (monicQLaguerre 9 δ (49 / 50))).erase
          (qLaguerreRecA 9 δ (49 / 50))) := by
  let q : ℝ := 49 / 50; let u₁ : ℝ := 257 / 250; let u₂ : ℝ := 103 / 100
  have ⟨hq₀, hq₁⟩ : (0 : ℝ) < q ∧ q < 1 := ⟨by norm_num [q], by norm_num [q]⟩
  let δOf : ℝ → ℝ := fun u ↦ Real.log u / Real.log q
  let f : ℝ → ℝ := fun u ↦ (monicQLaguerre 9 (δOf u) q).eval (qLaguerreRecA 9 (δOf u) q)
  have hf_cont : ContinuousOn f (Set.Icc u₁ u₂) := (continuous_eval_monicQLaguerre_param 9 hq₀
    (continuous_qLaguerreRecA 9 hq₀)).comp_continuousOn ((Real.continuousOn_log.mono fun u hu ↦
    ne_of_gt (by dsimp [u₁] at hu; linarith [hu.1] : 0 < u)).div_const _)
  have hf1 : 0 < f u₁ := pos_of_memIvl_of_pos_lo (eval_recA_cert_mem 9 (ivlOfRat 257 250)
    (recAGen 9 (ivlOfRat 257 250) (qPowIvl 49 50)) w1P1₁ 49 50 w1Rest₁ (by decide)
    (by norm_num [q]) (rpow_log_div_log hq₀ hq₁.ne (by norm_num [u₁]))
    (rat_mem_ivlOfRat 257 250 (by norm_num) (by norm_num [u₁])) (by decide) (by decide) w1_c1_ok)
    (by decide)
  have hf2 : f u₂ < 0 := neg_of_memIvl_of_neg_hi (eval_recA_cert_mem 9 (ivlOfRat 103 100)
    (recAGen 9 (ivlOfRat 103 100) (qPowIvl 49 50)) w1P1₂ 49 50 w1Rest₂ (by decide)
    (by norm_num [q]) (rpow_log_div_log hq₀ hq₁.ne (by norm_num [u₂]))
    (rat_mem_ivlOfRat 103 100 (by norm_num) (by norm_num [u₂])) (by decide) (by decide) w1_c2_ok)
    (by decide)
  rcases exists_Ioo_root_of_pos_neg (by norm_num [u₁, u₂]) rfl rfl hf_cont hf1 hf2 with
    ⟨u, huI, hu0⟩
  have hδ := delta_mem_Ioo_of_u_mem hq₀ hq₁ ((by norm_num [q, u₁] : q⁻¹ < u₁).trans huI.1)
    (huI.2.trans (by norm_num [q, u₂]))
  have hnot := (not_isCoprime_sub_two_iff_eval_recA_eq_zero (by omega) hδ.1 hδ.2 hq₀ hq₁).mpr hu0
  have hnst := monicQLaguerre_nst1 (by omega) hδ.1 hδ.2 hq₀ hq₁ hnot
  exact ⟨δOf u, hδ.1, hδ.2, hnot, hnst.2.1, hnst.2.2.1, hnst.2.2.2.1, hnst.2.2.2.2⟩

/-- Small-`n` non-vacuity witness for Theorem 9 (``): for `n = 4` and `q = 1 / 2`,
there exists `δ ∈ (-2, -1)` at which `monicQLaguerre 4 δ (1 / 2)` and
`monicQLaguerre 4 (δ + 2) (1 / 2)` satisfy `z_{2, 4} < c_4`, share the common root
`qLaguerreParamC 4 δ (1 / 2)`, and satisfy the full interlacing conclusion of
`monicQLaguerre_nst2`. -/
theorem monicQLaguerre_nst2_witness :
    ∃ δ : ℝ, -2 < δ ∧ δ < -1 ∧
      ¬ IsCoprime (monicQLaguerre 4 δ (1 / 2)) (monicQLaguerre 4 (δ + 2) (1 / 2)) ∧
      monicQLaguerreZero 4 δ (1 / 2) ⟨1, by omega⟩ < qLaguerreParamC 4 δ (1 / 2) ∧
      (qLaguerreParamC 4 δ (1 / 2) ∈ (monicQLaguerre 4 δ (1 / 2)).roots ∧
        qLaguerreParamC 4 δ (1 / 2) ∈ (monicQLaguerre 4 (δ + 2) (1 / 2)).roots) ∧
      (∀ r, r ∈ (monicQLaguerre 4 δ (1 / 2)).roots →
        r ∈ (monicQLaguerre 4 (δ + 2) (1 / 2)).roots → r = qLaguerreParamC 4 δ (1 / 2)) ∧
      (monicQLaguerreZero 4 (δ + 2) (1 / 2) ⟨0, by omega⟩ < qLaguerreParamC 4 δ (1 / 2) ∧
        qLaguerreParamC 4 δ (1 / 2) < monicQLaguerreZero 4 (δ + 2) (1 / 2) ⟨3, by omega⟩) ∧
      monicQLaguerreZero 4 δ (1 / 2) ⟨1, by omega⟩ <
        monicQLaguerreZero 4 (δ + 2) (1 / 2) ⟨0, by omega⟩ ∧
      StrictInterlacesSets (rootsIn (Set.Ioi 0) (monicQLaguerre 4 δ (1 / 2)))
        ((rootsIn (Set.Ioi 0) (monicQLaguerre 4 (δ + 2) (1 / 2))).erase
          (qLaguerreParamC 4 δ (1 / 2))) := by
  let q : ℝ := 1 / 2; let u₁ : ℝ := 17 / 5; let u₂ : ℝ := 7 / 2
  have ⟨hq₀, hq₁⟩ : (0 : ℝ) < q ∧ q < 1 := ⟨by norm_num [q], by norm_num [q]⟩
  let δOf : ℝ → ℝ := fun u ↦ Real.log u / Real.log q
  let f : ℝ → ℝ := fun u ↦ (monicQLaguerre 4 (δOf u) q).eval (qLaguerreParamC 4 (δOf u) q)
  have hf_cont : ContinuousOn f (Set.Icc u₁ u₂) := (continuous_eval_monicQLaguerre_param 4 hq₀
    (continuous_qLaguerreParamC 4 hq₀)).comp_continuousOn ((Real.continuousOn_log.mono fun u hu ↦
    ne_of_gt (by dsimp [u₁] at hu; linarith [hu.1] : 0 < u)).div_const _)
  have hqI := rat_mem_ivlOfRat (x := q) 1 2 (by norm_num) (by norm_num [q])
  let uI₁ := ivlOfRat 17 5; let uI₂ := ivlOfRat 7 2
  have hu₁ := rat_mem_ivlOfRat (x := u₁) 17 5 (by norm_num) (by norm_num [u₁])
  have hu₂ := rat_mem_ivlOfRat (x := u₂) 7 2 (by norm_num) (by norm_num [u₂])
  have hf1 : 0 < f u₁ := pos_of_memIvl_of_pos_lo (evalQLaguerreIvl_sound 4 hq₀
    (rpow_log_div_log hq₀ hq₁.ne (by norm_num [u₁])) hu₁ hqI (paramCIvl_sound 4 hq₀
      (rpow_log_div_log hq₀ hq₁.ne (by norm_num [u₁])) hu₁ hqI (by decide)) (by decide))
    (by decide)
  have hf2 : f u₂ < 0 := neg_of_memIvl_of_neg_hi (evalQLaguerreIvl_sound 4 hq₀
    (rpow_log_div_log hq₀ hq₁.ne (by norm_num [u₂])) hu₂ hqI (paramCIvl_sound 4 hq₀
      (rpow_log_div_log hq₀ hq₁.ne (by norm_num [u₂])) hu₂ hqI (by decide)) (by decide))
    (by decide)
  rcases exists_Ioo_root_of_pos_neg (by norm_num [u₁, u₂]) rfl rfl hf_cont hf1 hf2 with
    ⟨u, huI, hu0⟩
  have hδ := delta_mem_Ioo_of_u_mem hq₀ hq₁ ((by norm_num [q, u₁] : q⁻¹ < u₁).trans huI.1)
    (huI.2.trans (by norm_num [q, u₂]))
  let uI_span : Ivl := (uI₁.1, uI₂.2)
  have hu_span : u ∈ᵥ uI_span :=
    ⟨((memIvl_iff u₁ uI₁).mp hu₁).1.trans huI.1.le,
     huI.2.le.trans ((memIvl_iff u₂ uI₂).mp hu₂).2⟩
  have hqu := rpow_log_div_log hq₀ hq₁.ne ((by norm_num [u₁] : 0 < u₁).trans huI.1)
  have hev1_pos : 0 < (monicQLaguerre 4 (δOf u) q).eval 1 := pos_of_memIvl_of_pos_lo
    (evalQLaguerreIvl_sound 4 hq₀ hqu hu_span hqI ivlOne_sound (by decide)) (by decide)
  have hev0_neg : (monicQLaguerre 4 (δOf u) q).eval 0 < 0 := by
    have h0 := eval_zero_monicQLaguerre_sign_of_mem_Ioo (n := 4) (by omega) hδ.1 hδ.2 hq₀ hq₁
    norm_num at h0; exact h0
  have hc_gt_1 : 1 < qLaguerreParamC 4 (δOf u) q :=
    (by rw [lt_div_iff₀ precScale_pos, one_mul, ← cast_precScaleInt]
        exact Int.cast_lt.mpr (by decide) :
      (1 : ℝ) < ((paramCIvl 4 uI_span (ivlOfRat 1 2)).1 : ℝ) / precScale).trans_le
      ((memIvl_iff _ _).mp (paramCIvl_sound 4 hq₀ hqu hu_span hqI (by decide))).1
  have hlt := (second_zero_lt_of_eval_pos (by omega) hδ.1 hδ.2 hq₀ hq₁ zero_lt_one hev0_neg
    hev1_pos).trans hc_gt_1
  have hnot := (not_isCoprime_shift_two_iff_eval_paramC_eq_zero (by omega) hδ.1 hδ.2 hq₀ hq₁).mpr
    hu0
  have hnst := monicQLaguerre_nst2 (by omega) hδ.1 hδ.2 hq₀ hq₁ hnot hlt
  exact ⟨δOf u, hδ.1, hδ.2, hnot, hlt, hnst.2.1, hnst.2.2.1, hnst.2.2.2.1,
    hnst.2.2.2.2.1, hnst.2.2.2.2.2⟩

private def ex1U1 : Ivl := s2 0x100dd3fc740893c8679709ce0177ac8fc26 0x36d96732cd157599
private def ex1Z1 : Ivl := s2 0x2adf85163194030b8ee469eb1428d4343e 0x44156da794d3c0b5
private def ex1P1₁ : Ivl := s2 0x2af77d0d80d15f07d7126af897cc41bf46 0x7ac4b4937aa5bdd1
private def ex1Rest₁ : List Ivl := [s2 0x6f3f481dde0b1c39b910ace61092f1d97 0x28b638083f132f7b,
  s2 0x1150745bf08fd0d5bc311704f21455ef4 0x9c22733f6abb828,
  s2 0x295a2b124ba7edf337bc4090f5739221 0x20037e7dfec9d5e,
  s2 0x5e6a40523c3240408974beb3e93d1f4 0x5e9d5a462f9387,
  s2 0xcd4b4980ee7d40b39d228dbc5ca1f1 0x101925273c8815,
  s2 0x1a730293bcf7777fac6c620f5439cc 0x28d1a7c4078ea,
  s2 0x336783bbbe992b19c90e17cabff2c 0x60fbd1b6b383,
  s2 0x5d8cc25859b487dec7ecdbf407f2 0xd8a48a1122e,
  s2 0x9e07819a98c9e369e983db2bde5 0x1c7db201dd9, s2 0xf4eac5374cc5e9be884029c877 0x3889ad0d73,
  s2 0x15697e221ee9316bc826060573 0x69e8b3089, s2 0x1a5f0f98986a728a471ed7640 0xbb818b68,
  s2 0x1b6a311f8894f65ce080e745 0x13a5eca2, s2 0x1606c5274bb8c0a841aff9b 0x1f4c293,
  s2 0xa40149acf37176f32c4a7 0x2f9aaf, s2 (-0x3466385b9fddcb973e19) 0x459f4,
  s2 (-0xa6bdd37c2bfcaa78e25) 0x62f0, s2 (-0x5c7e449282d166a3a1) 0x89e,
  s2 0x59775c19d2cfb62d4 0xbd, s2 0x943f1201bc0fbc66 0x11, s2 (-0x21cad7feb51977c) 3,
  s2 (-0xca5cb135eb6705) 1, s2 (-0x1ef3f0124) 1, s2 0x13c5b78879671 1, s2 0x3516486 1]
private def ex1U2 : Ivl := s2 0x100dd3cff1f1109a69d56b273d143a86602 0x36d89d1d605864b4
private def ex1Z2 : Ivl := s2 0x2adf888a273f7f7b2cabb1c42aaa7cdbba 0x44147448fadef0d4
private def ex1P1₂ : Ivl := s2 0x2af77dbbfcd48484a78d89902827f19f25 0x7ac2f1bac55c2276
private def ex1Rest₂ : List Ivl := [s2 0x6f3f4b82d4afe03fcc52a34fb6bfa7c0e 0x28b5a35d81e82fba,
  s2 0x1150751dd7fbef6ef03208deb7a6f50c5 0x9c203be67766a3b,
  s2 0x295a2d5bdb67a361052b021e4c4202a6 0x20030aba2f16aa8,
  s2 0x5e6a4672b7a05016d59b95617a50be5 0x5e9c05d26a56f5,
  s2 0xcd4b584c62eea2f1a3f5ebfb8f0800 0x1018eb857d54e2,
  s2 0x1a7304983362c186d3cf83f8d5e156 0x28d1166887bc5,
  s2 0x336787add22c64fc2056580b7f6bd 0x60fa7a48349c,
  s2 0x5d8cc91eb5ee6bd9375d1371c4e2 0xd8a18f79b89,
  s2 0x9e078b586936999b3a41899e856 0x1c7d4e5cf3e, s2 0xf4eacf782330883daaca77a0da 0x3888e8b75f,
  s2 0x15697e51c7d8a54e4a33f68b96 0x69e7462ad, s2 0x1a5f0e60309e506ea0bbb6be2 0xbb7f0b52,
  s2 0x1b6a2d3986fa69fd61d55728 0x13a5aa47, s2 0x1606bdb60e2da87af480236 0x1f4bc0e,
  s2 0xa400a7891c7fdef793622 0x2f9a13, s2 (-0x3466cbf049f0dee1668b) 0x459e6,
  s2 (-0xa6be047537e5d7ad9db) 0x62ef, s2 (-0x5c7debae05f0a24760) 0x89e,
  s2 0x5977e81903331adda 0xbd, s2 0x943f1c72fa0ba0f4 0x11, s2 (-0x21cb88637652324) 2,
  s2 (-0xca5d213ee7ee1e) 1, s2 0xc8de520da 1, s2 0x13c5c7a474014 1, s2 (-0x158823d7) 1]
private lemma ex1_u1_ok : ivlSubsumes (rpowExpIvl 8 3 1000 (-112175) 100000) ex1U1 = true := by
  decide
private lemma ex1_u2_ok : ivlSubsumes (rpowExpIvl 8 3 1000 (-1121695) 1000000) ex1U2 = true := by
  decide
private lemma ex1_uspan_ok : ivlSubsumes ((rpowExpIvl 8 3 1000 (-1121695) 1000000).1,
    (rpowExpIvl 8 3 1000 (-112175) 100000).2) (ex1U2.1, ex1U1.2) = true := by decide
private lemma ex1_c1_ok : checkQLagCert ex1U1 ex1Z1 997 1000 ex1P1₁ ex1Rest₁ = true := by decide
private lemma ex1_c2_ok : checkQLagCert ex1U2 ex1Z2 997 1000 ex1P1₂ ex1Rest₂ = true := by decide

/-- Evaluation at the rounded 6-digit parameter `-1.121695` in Example 1 (``,
`main.tex:575-581`) is strictly negative. -/
theorem monicQLaguerre_ex1_approx_neg :
    (monicQLaguerre 26 (-1121695 / 1000000) (997 / 1000)).eval
      (qLaguerreRecA 26 (-1121695 / 1000000) (997 / 1000)) < 0 :=
  neg_of_memIvl_of_neg_hi (eval_recA_cert_mem 26 ex1U2 ex1Z2 ex1P1₂ 997 1000 ex1Rest₂ (by decide)
    (by norm_num) rfl (rpow_rat_subsumes 8 3 1000 (-1121695) 1000000 ex1U2 (by decide)
      (by norm_num) (by norm_num) (by decide) ex1_u2_ok)
    (by decide) (by decide) ex1_c2_ok) (by decide)

/-- Example 1 (``, `main.tex:575-581`): for `q = 997 / 1000` and `n = 26`, there
exists `δ ∈ (-1.12175, -1.121695)` satisfying the common-zero and interlacing conclusions of
Theorem 8 (`monicQLaguerre_nst1`), with `|qLaguerreRecA 26 δ (997 / 1000) - 0.167473| < 1e-5`. -/
theorem monicQLaguerre_ex1 :
    ∃ δ ∈ Set.Ioo (-1.12175 : ℝ) (-1.121695 : ℝ),
      -2 < δ ∧ δ < -1 ∧
      ¬ IsCoprime (monicQLaguerre 26 δ (997 / 1000)) (monicQLaguerre 24 δ (997 / 1000)) ∧
      |qLaguerreRecA 26 δ (997 / 1000) - 167473 / 1000000| < 1 / 100000 ∧
      (qLaguerreRecA 26 δ (997 / 1000) ∈ (monicQLaguerre 26 δ (997 / 1000)).roots ∧
        qLaguerreRecA 26 δ (997 / 1000) ∈ (monicQLaguerre 24 δ (997 / 1000)).roots) ∧
      (∀ r, r ∈ (monicQLaguerre 26 δ (997 / 1000)).roots →
        r ∈ (monicQLaguerre 24 δ (997 / 1000)).roots → r = qLaguerreRecA 26 δ (997 / 1000)) ∧
      (monicQLaguerreZero 26 δ (997 / 1000) ⟨1, by omega⟩ < qLaguerreRecA 26 δ (997 / 1000) ∧
        qLaguerreRecA 26 δ (997 / 1000) <
          monicQLaguerreZero 26 δ (997 / 1000) ⟨25, by omega⟩) ∧
      StrictInterlacesSets (rootsIn (Set.Ioi 0) (monicQLaguerre 24 δ (997 / 1000)))
        ((rootsIn (Set.Ioi 0) (monicQLaguerre 26 δ (997 / 1000))).erase
          (qLaguerreRecA 26 δ (997 / 1000))) := by
  let q : ℝ := 997 / 1000; let δ₁ : ℝ := -112175 / 100000; let δ₂ : ℝ := -1121695 / 1000000
  have ⟨hq₀, hq₁⟩ : (0 : ℝ) < q ∧ q < 1 := ⟨by norm_num [q], by norm_num [q]⟩
  let f : ℝ → ℝ := fun δ ↦ (monicQLaguerre 26 δ q).eval (qLaguerreRecA 26 δ q)
  have hf_cont := continuous_eval_monicQLaguerre_param 26 hq₀ (continuous_qLaguerreRecA 26 hq₀)
  have hf1 : 0 < f δ₁ := pos_of_memIvl_of_pos_lo (eval_recA_cert_mem 26 ex1U1 ex1Z1 ex1P1₁ 997
    1000 ex1Rest₁ (by decide) (by norm_num [q]) rfl (rpow_rat_subsumes 8 3 1000 (-112175) 100000
      ex1U1 (by decide) (by norm_num [q]) (by norm_num [δ₁]) (by decide) ex1_u1_ok)
    (by decide) (by decide) ex1_c1_ok) (by decide)
  rcases exists_Ioo_root_of_pos_neg (a := -1.12175) (b := -1.121695) (by norm_num [δ₁, δ₂])
    (by norm_num [δ₁]) (by norm_num [δ₂]) hf_cont.continuousOn hf1 monicQLaguerre_ex1_approx_neg
    with ⟨δ, hδ_Ioo, hδ0⟩
  have hδ_range : -2 < δ ∧ δ < -1 := ⟨by linarith [hδ_Ioo.1], by linarith [hδ_Ioo.2]⟩
  have hu_raw : q ^ δ ∈ᵥ (ex1U2.1, ex1U1.2) := rpow_Icc_subsumes 8 3 1000 (-112175) 100000
    (-1121695) 1000000 (ex1U2.1, ex1U1.2) (by decide) (by norm_num [q])
    ⟨by push_cast; linarith [hδ_Ioo.1], by push_cast; linarith [hδ_Ioo.2]⟩
    (by decide) (by decide) ex1_uspan_ok
  have ha_approx : |qLaguerreRecA 26 δ q - 167473 / 1000000| < 1 / 100000 :=
    abs_sub_lt_of_memIvl (a := 167463) (b := 167483) (d := 1000000) (by norm_num)
      (recAGen_sound (n := 26) (by omega) hq₀ rfl hu_raw
        (rat_qPowIvl_sound 997 1000 (by norm_num) (by norm_num [q])) (by decide))
      (by decide) (by decide) (by norm_num) (by norm_num)
  have hnot := (not_isCoprime_sub_two_iff_eval_recA_eq_zero (by omega) hδ_range.1 hδ_range.2 hq₀
    hq₁).mpr hδ0
  have hnst := monicQLaguerre_nst1 (by omega) hδ_range.1 hδ_range.2 hq₀ hq₁ hnot
  exact ⟨δ, hδ_Ioo, hδ_range.1, hδ_range.2, hnot, ha_approx, hnst.2.1, hnst.2.2.1,
    hnst.2.2.2.1, hnst.2.2.2.2⟩

private def ex2U1 : Ivl := s9 0x120666edd78290271 0x29
private def ex2Z1 : Ivl := s9 0x473aaa7f8664810b 0xc1
private def ex2P1₁ : Ivl := s9 0x557c120eb76becd8 0xe8
private def ex2Rest₁ : List Ivl := [s9 0x13130a9904651ccb 0x83, s9 0x13e91d7eaa9e239 0x1e,
  s9 (-0x7419abed728112) 8, s9 0x1326441e08ee61 6, s9 0x31c855a1e5f2e 6,
  s9 (-0x6ecb52ab3764d) 7, s9 0x6d93c5ae29668 0xc, s9 (-0x61bb93b6f52af) 0x18,
  s9 0x5233f3667b0bf 0x3d, s9 (-0x3417a1c716df2) 0xc2, s9 (-0x20f4852e5cca6) 0x2f4,
  s9 0x1357c96caa1d86 0xe03, s9 (-0x4f9e6a5a02124b) 0x5036, s9 0x1318ece2d1edc9f 0x225c8,
  s9 (-0x4cc22b9e5b325d3) 0x118389, s9 0x1501386ee1555d8e 0xa906a5,
  s9 (-0x65d51817ad01fea8) 0x781a98c, s9 0x22629615d6c00df1a 0x64230a1f,
  s9 (-0xcf2227e328218eb9f) 0x61a093a61, s9 0x569191c305c8a03e0e 0x6ef6b607f1,
  s9 (-0x27ba8ca488220061381) 0x92a58c787a9, s9 0x13921a067852b286c491 0xe0d090c61d98,
  s9 (-0x9d0ea101a97ef6d78945) 0x18ef6089cc9666,
  s9 0x43acb6f101f2f7fc804f5 0x3320bd224a2483a, s9 0xb5fe4317180725c22ce 0x78ecef19dca83135]
private def ex2U2 : Ivl := s9 0x12066632b98e07374 0x29
private def ex2Z2 : Ivl := s9 0x473a79844e2bde05 0xc1
private def ex2P1₂ : Ivl := s9 0x557bd745f41a3622 0xe8
private def ex2Rest₂ : List Ivl := [s9 0x1312e93f189ed5d3 0x83, s9 0x13e8a6dddb053d6 0x1e,
  s9 (-0x7418dda726e7f0) 8, s9 0x132680e425fdbb 6, s9 0x31c49fb71dd6d 5,
  s9 (-0x6ec933795e7dd) 6, s9 0x6d92e34fa87f7 0xa, s9 (-0x61bbb0187a180) 0x14,
  s9 0x523528cffc006 0x34, s9 (-0x341a8cbe79b11) 0xa4, s9 (-0x20ee448548b3f) 0x281,
  s9 0x1356ef20590b47 0xbe1, s9 (-0x4f9c751b5b37a3) 0x4400, s9 0x1318a1d19015db8 0x1d216,
  s9 (-0x4cc17adf63457ad) 0xed8ff, s9 0x150124d1e49ffd58 0x8f4b80,
  s9 (-0x65d53e832131c109) 0x65d2087, s9 0x2262d2ae2de553749 0x54e4a1c1,
  s9 (-0xcf24dec5949f2475b) 0x52c3fdb40, s9 0x569360ac854ad82f0d 0x5e126b0fb2,
  s9 (-0x27bbce32af396f2c828) 0x7c52b4f38af, s9 0x13930ca130f115186852 0xbe978b9bbb38,
  s9 (-0x9d1b4ac97ee88e36a87e) 0x1523a9b9691e6f,
  s9 0x43b88a80552e0e105fd84 0x2b584e1aa418f68, s9 (-0x10ca5d7425485e5d0eb) 0x668488bc99905878]
private lemma ex2_u1_ok : ivlSubsumes (rpowExpIvl 14 3 50 (-192599) 100000) ex2U1 = true := by
  decide
private lemma ex2_u2_ok : ivlSubsumes (rpowExpIvl 14 3 50 (-192598) 100000) ex2U2 = true := by
  decide
private lemma ex2_uspan_ok : ivlSubsumes ((rpowExpIvl 14 3 50 (-192598) 100000).1,
    (rpowExpIvl 14 3 50 (-192599) 100000).2) (ex2U2.1, ex2U1.2) = true := by decide
private lemma ex2_c1_ok : checkQLagCert ex2U1 ex2Z1 94 100 ex2P1₁ ex2Rest₁ = true := by decide
private lemma ex2_c2_ok : checkQLagCert ex2U2 ex2Z2 94 100 ex2P1₂ ex2Rest₂ = true := by decide

/-- Example 2 (``, `main.tex:582-587`): for `q = 94 / 100` and `n = 26`, there exists
`δ ∈ (-1.92599, -1.92598)` satisfying `z_{2, 26} < c_{26}` and the common-zero and interlacing
conclusions of Theorem 9 (`monicQLaguerre_nst2`), with
`|qLaguerreParamC 26 δ (94 / 100) - 0.278236| < 1e-5`. -/
theorem monicQLaguerre_ex2 :
    ∃ δ ∈ Set.Ioo (-1.92599 : ℝ) (-1.92598 : ℝ),
      -2 < δ ∧ δ < -1 ∧
      ¬ IsCoprime (monicQLaguerre 26 δ (94 / 100)) (monicQLaguerre 26 (δ + 2) (94 / 100)) ∧
      monicQLaguerreZero 26 δ (94 / 100) ⟨1, by omega⟩ < qLaguerreParamC 26 δ (94 / 100) ∧
      |qLaguerreParamC 26 δ (94 / 100) - 278236 / 1000000| < 1 / 100000 ∧
      (qLaguerreParamC 26 δ (94 / 100) ∈ (monicQLaguerre 26 δ (94 / 100)).roots ∧
        qLaguerreParamC 26 δ (94 / 100) ∈ (monicQLaguerre 26 (δ + 2) (94 / 100)).roots) ∧
      (∀ r, r ∈ (monicQLaguerre 26 δ (94 / 100)).roots →
        r ∈ (monicQLaguerre 26 (δ + 2) (94 / 100)).roots →
          r = qLaguerreParamC 26 δ (94 / 100)) ∧
      (monicQLaguerreZero 26 (δ + 2) (94 / 100) ⟨0, by omega⟩ <
          qLaguerreParamC 26 δ (94 / 100) ∧
        qLaguerreParamC 26 δ (94 / 100) <
          monicQLaguerreZero 26 (δ + 2) (94 / 100) ⟨25, by omega⟩) ∧
      monicQLaguerreZero 26 δ (94 / 100) ⟨1, by omega⟩ <
        monicQLaguerreZero 26 (δ + 2) (94 / 100) ⟨0, by omega⟩ ∧
      StrictInterlacesSets (rootsIn (Set.Ioi 0) (monicQLaguerre 26 δ (94 / 100)))
        ((rootsIn (Set.Ioi 0) (monicQLaguerre 26 (δ + 2) (94 / 100))).erase
          (qLaguerreParamC 26 δ (94 / 100))) := by
  let q : ℝ := 94 / 100; let δ₁ : ℝ := -192599 / 100000; let δ₂ : ℝ := -192598 / 100000
  have ⟨hq₀, hq₁⟩ : (0 : ℝ) < q ∧ q < 1 := ⟨by norm_num [q], by norm_num [q]⟩
  let f : ℝ → ℝ := fun δ ↦ (monicQLaguerre 26 δ q).eval (qLaguerreParamC 26 δ q)
  have hf_cont := continuous_eval_monicQLaguerre_param 26 hq₀ (continuous_qLaguerreParamC 26 hq₀)
  have hf1 : 0 < f δ₁ := pos_of_memIvl_of_pos_lo (eval_paramC_cert_mem 26 ex2U1 ex2Z1 ex2P1₁ 94
    100 ex2Rest₁ (by decide) (by norm_num [q]) rfl (rpow_rat_subsumes 14 3 50 (-192599) 100000
      ex2U1 (by decide) (by norm_num [q]) (by norm_num [δ₁]) (by decide) ex2_u1_ok)
    (by decide) (by decide) ex2_c1_ok) (by decide)
  have hf2 : f δ₂ < 0 := neg_of_memIvl_of_neg_hi (eval_paramC_cert_mem 26 ex2U2 ex2Z2 ex2P1₂ 94
    100 ex2Rest₂ (by decide) (by norm_num [q]) rfl (rpow_rat_subsumes 14 3 50 (-192598) 100000
      ex2U2 (by decide) (by norm_num [q]) (by norm_num [δ₂]) (by decide) ex2_u2_ok)
    (by decide) (by decide) ex2_c2_ok) (by decide)
  rcases exists_Ioo_root_of_pos_neg (a := -1.92599) (b := -1.92598) (by norm_num [δ₁, δ₂])
    (by norm_num [δ₁]) (by norm_num [δ₂]) hf_cont.continuousOn hf1 hf2 with ⟨δ, hδ_Ioo, hδ0⟩
  have hδ_range : -2 < δ ∧ δ < -1 := ⟨by linarith [hδ_Ioo.1], by linarith [hδ_Ioo.2]⟩
  let uI_span : Ivl := (ex2U2.1, ex2U1.2)
  have hu_span : q ^ δ ∈ᵥ uI_span := rpow_Icc_subsumes 14 3 50 (-192599) 100000 (-192598) 100000
    uI_span (by decide) (by norm_num [q])
    ⟨by push_cast; linarith [hδ_Ioo.1], by push_cast; linarith [hδ_Ioo.2]⟩
    (by decide) (by decide) ex2_uspan_ok
  have hc_approx : |qLaguerreParamC 26 δ q - 278236 / 1000000| < 1 / 100000 :=
    abs_sub_lt_of_memIvl (a := 278226) (b := 278246) (d := 1000000) (by norm_num)
      (paramCGen_sound 26 hq₀ rfl hu_span (rat_qPowIvl_sound 94 100 (by norm_num)
        (by norm_num [q])) (by decide)) (by decide) (by decide) (by norm_num) (by norm_num)
  have hev01_pos : 0 < (monicQLaguerre 2 δ q).eval (1 / 10) := pos_of_memIvl_of_pos_lo
    (evalQLaguerreIvl_sound 2 hq₀ rfl hu_span (rat_mem_ivlOfRat 94 100 (by norm_num)
      (by norm_num [q])) (rat_mem_ivlOfRat 1 10 (by norm_num) (by norm_num)) (by decide))
    (by decide)
  have hev0_neg : (monicQLaguerre 2 δ q).eval 0 < 0 := by
    have h0 := eval_zero_monicQLaguerre_sign_of_mem_Ioo (n := 2) (by omega) hδ_range.1 hδ_range.2
      hq₀ hq₁
    norm_num [q] at h0 ⊢; exact h0
  have hlt : monicQLaguerreZero 26 δ q ⟨1, by omega⟩ < qLaguerreParamC 26 δ q :=
    (second_zero_le_two (by omega) hδ_range.1 hδ_range.2 hq₀ hq₁).trans_lt
      ((second_zero_lt_of_eval_pos (by omega) hδ_range.1 hδ_range.2 hq₀ hq₁
        (by norm_num : (0 : ℝ) < 1 / 10) hev0_neg hev01_pos).trans
        (by linarith [(abs_sub_lt_iff.mp hc_approx).2]))
  have hnot := (not_isCoprime_shift_two_iff_eval_paramC_eq_zero (by omega) hδ_range.1 hδ_range.2
    hq₀ hq₁).mpr hδ0
  have hnst := monicQLaguerre_nst2 (by omega) hδ_range.1 hδ_range.2 hq₀ hq₁ hnot hlt
  exact ⟨δ, hδ_Ioo, hδ_range.1, hδ_range.2, hnot, hlt, hc_approx, hnst.2.1, hnst.2.2.1,
    hnst.2.2.2.1, hnst.2.2.2.2.1, hnst.2.2.2.2.2⟩

end WitnessesAndExamples

end Papers.arxiv_2108_07517
