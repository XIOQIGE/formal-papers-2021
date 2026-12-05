module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Fefferman, "Invariant Curves for
   Degenerate Hyperbolic Maps of the Plane", arXiv:2108.04887, https://arxiv.org/abs/2108.04887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04887.CurveBounds

import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-Order Curve Preservation (Assertions 4 and 5)

Formalizes Assertions 4 and 5 of Section 2.2 of Charles Fefferman, *Invariant Curves for
Degenerate Hyperbolic Maps of the Plane* (`arXiv:2108.04887`).

## Main declarations

- `Papers.arxiv_2108_04887.assertion4`: Section 2.2, Assertion 4 (``),
  inductive preservation of the `m̄`-th derivative bound (`2 ≤ m̄ ≤ N - 10`) using Faà di Bruno's
  formula and Leibniz's rule.
- `Papers.arxiv_2108_04887.assertion5`: Section 2.2, Assertion 5 (``),
  existence of constants `K : ℕ → ℝ` (with `K 0 = 1`), `C ≥ 1`, and `δ > 0` such that `Φ`
  preserves `SatisfiesCurveBounds N (N - 10) K` on `[0, xmax]` (`0 < xmax ≤ δ`) and advances
  `Xmax = (Φ (xmax, f xmax)).1` by `|Xmax - (xmax + xmax ^ 2)| ≤ C * xmax ^ 3`.

## Source correspondence

Corresponds to `main1.tex`:
- Section 2.2, Assertion 4 (``): `assertion4`.
- Section 2.2, Assertion 5 (``): `assertion5`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2108_04887

/-! ### Higher-Order Derivative Helpers for Assertion 4 -/

/-- Leibniz bound on `iteratedDerivWithin p (g * h) (Icc 0 xmax) x` when
`|g^(j)| ≤ Cg * x ^ (a - j)` and `|h^(j)| ≤ Ch * x ^ (b - j)`. -/
private lemma abs_iteratedDerivWithin_mul_pow_bound {g h : ℝ → ℝ} {xmax Cg Ch : ℝ}
    {a b p : ℕ} (hxmax_pos : 0 < xmax) (hxmax1 : xmax ≤ 1)
    (hg_cd : ContDiffOn ℝ ∞ g (Icc 0 xmax)) (hh_cd : ContDiffOn ℝ ∞ h (Icc 0 xmax))
    (hCg : 0 ≤ Cg) (hCh : 0 ≤ Ch)
    (hg : ∀ j ≤ p, ∀ x ∈ Icc 0 xmax,
      |iteratedDerivWithin j g (Icc 0 xmax) x| ≤ Cg * x ^ (a - j))
    (hh : ∀ j ≤ p, ∀ x ∈ Icc 0 xmax,
      |iteratedDerivWithin j h (Icc 0 xmax) x| ≤ Ch * x ^ (b - j))
    {x : ℝ} (hx : x ∈ Icc 0 xmax) :
    |iteratedDerivWithin p (g * h) (Icc 0 xmax) x| ≤
      ((2 : ℝ) ^ p * Cg * Ch) * x ^ (a + b - p) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax_pos
  have hleib := iteratedDerivWithin_mul (𝕜 := ℝ) (n := p) (s := Icc 0 xmax) hx huniq
    ((hg_cd x hx).of_le (by simp : (p : ℕ∞ω) ≤ ∞))
    ((hh_cd x hx).of_le (by simp : (p : ℕ∞ω) ≤ ∞))
  rw [hleib]
  have hx0 : 0 ≤ x := hx.1
  have hx_le1 : x ≤ 1 := hx.2.trans hxmax1
  have hterm : ∀ i ∈ Finset.range (p + 1),
      |(p.choose i : ℝ) * iteratedDerivWithin i g (Icc 0 xmax) x *
        iteratedDerivWithin (p - i) h (Icc 0 xmax) x| ≤
      (p.choose i : ℝ) * (Cg * Ch * x ^ (a + b - p)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ p := by omega
    have hpi_le : p - i ≤ p := Nat.sub_le p i
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hprod : |iteratedDerivWithin i g (Icc 0 xmax) x| *
        |iteratedDerivWithin (p - i) h (Icc 0 xmax) x| ≤
        Cg * Ch * x ^ (a + b - p) := by
      have hpow : x ^ ((a - i) + (b - (p - i))) ≤ x ^ (a + b - p) :=
        pow_le_pow_of_le_one hx0 hx_le1 (by omega)
      calc |iteratedDerivWithin i g (Icc 0 xmax) x| *
            |iteratedDerivWithin (p - i) h (Icc 0 xmax) x|
          ≤ (Cg * x ^ (a - i)) * (Ch * x ^ (b - (p - i))) :=
            mul_le_mul (hg i hi_le x hx) (hh (p - i) hpi_le x hx) (abs_nonneg _) (by positivity)
        _ = Cg * Ch * x ^ ((a - i) + (b - (p - i))) := by rw [pow_add]; ring
        _ ≤ Cg * Ch * x ^ (a + b - p) := mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
  have hsum_choose : (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ)) = (2 : ℝ) ^ p := by
    exact_mod_cast Nat.sum_range_choose p
  calc |∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℝ) * iteratedDerivWithin i g (Icc 0 xmax) x *
            iteratedDerivWithin (p - i) h (Icc 0 xmax) x|
      ≤ ∑ i ∈ Finset.range (p + 1),
          |(p.choose i : ℝ) * iteratedDerivWithin i g (Icc 0 xmax) x *
            iteratedDerivWithin (p - i) h (Icc 0 xmax) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (Cg * Ch * x ^ (a + b - p)) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ)) * (Cg * Ch * x ^ (a + b - p)) :=
        (Finset.sum_mul _ _ _).symm
    _ = ((2 : ℝ) ^ p * Cg * Ch) * x ^ (a + b - p) := by rw [hsum_choose]; ring

/-- Bound on `|iteratedDerivWithin j (fun t ↦ t ^ k) (Icc 0 xmax) x| ≤ (k ! : ℝ) * x ^ (k - j)`
for all `j, k : ℕ` and `x ∈ [0, xmax]` (`0 < xmax`). -/
private lemma abs_iteratedDerivWithin_pow_le {xmax : ℝ} (hxmax_pos : 0 < xmax)
    (k j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 xmax) :
    |iteratedDerivWithin j (fun t : ℝ ↦ t ^ k) (Icc 0 xmax) x| ≤
      (Nat.factorial k : ℝ) * x ^ (k - j) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax_pos
  rw [iteratedDerivWithin_pow hx huniq k j, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (pow_nonneg hx.1 _)]
  have hdesc : (k.descFactorial j : ℝ) ≤ (Nat.factorial k : ℝ) := by
    have hk : k.descFactorial j ≤ Nat.factorial k := by
      rcases le_or_gt j k with hle | hgt
      · have hsplit : ∀ m, j ≤ m →
            k.descFactorial m = k.descFactorial j * (k - j).descFactorial (m - j) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ m hm ihm =>
            rw [Nat.descFactorial_succ, ihm]
            have hsub : k - m = (k - j) - (m - j) := by omega
            rw [show m + 1 - j = (m - j) + 1 by omega, Nat.descFactorial_succ, hsub]
            ring
        have hpos : 0 < (k - j).descFactorial (k - j) := by
          rw [Nat.descFactorial_self]; exact Nat.factorial_pos _
        calc k.descFactorial j = k.descFactorial j * 1 := (mul_one _).symm
          _ ≤ k.descFactorial j * (k - j).descFactorial (k - j) := Nat.mul_le_mul_left _ hpos
          _ = k.descFactorial k := (hsplit k hle).symm
          _ = k.factorial := Nat.descFactorial_self k
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
        exact Nat.zero_le _
    exact_mod_cast hk
  exact mul_le_mul_of_nonneg_right hdesc (pow_nonneg hx.1 _)

/-- Exact identity for `iteratedDerivWithin m (fun t ↦ f t * (1 - lam * t)) (Icc 0 xmax) x`:
it equals `(1 - lam * x) * f^{(m)}(x) - lam * m * f^{(m - 1)}(x)` for `m ≥ 1`. -/
private lemma iteratedDerivWithin_mul_one_sub_lam {f : ℝ → ℝ} {lam xmax : ℝ} {m : ℕ}
    (hxmax_pos : 0 < xmax) (hm : 1 ≤ m) (hf : ContDiffOn ℝ ∞ f (Icc 0 xmax))
    {x : ℝ} (hx : x ∈ Icc 0 xmax) :
    iteratedDerivWithin m (fun t ↦ f t * (1 - lam * t)) (Icc 0 xmax) x =
      (1 - lam * x) * iteratedDerivWithin m f (Icc 0 xmax) x -
        lam * (m : ℝ) * iteratedDerivWithin (m - 1) f (Icc 0 xmax) x := by
  have huniq : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax_pos
  let g : ℝ → ℝ := fun t ↦ 1 - lam * t
  have hg_cd : ContDiff ℝ ∞ g := contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hg_der : ∀ j : ℕ, iteratedDerivWithin j g (Icc 0 xmax) x =
      match j with
      | 0 => 1 - lam * x
      | 1 => -lam
      | _ + 2 => 0 := by
    intro j
    have heq : iteratedDerivWithin j g (Icc 0 xmax) x = iteratedDeriv j g x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv huniq (hg_cd.contDiffAt.of_le (by simp)) hx]
    rw [heq]
    have hderiv_g : ∀ t : ℝ, deriv g t = -lam := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      have hsub : HasDerivAt g (-lam) t := hlin.const_sub 1
      exact hsub.deriv
    cases j with
    | zero => simp [g]
    | succ j' =>
      cases j' with
      | zero => rw [iteratedDeriv_one]; exact hderiv_g x
      | succ j'' =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hd1 : deriv g = fun _ ↦ -lam := funext hderiv_g
        rw [hd1]
        have hd2 : deriv (fun _ : ℝ ↦ -lam) = fun _ ↦ 0 := by ext t; simp
        rw [hd2]
        simp
  have hleib := iteratedDerivWithin_mul (𝕜 := ℝ) (n := m) (s := Icc 0 xmax) (f := f) (g := g)
    hx huniq ((hf x hx).of_le (by simp : (m : ℕ∞ω) ≤ ∞))
    (hg_cd.contDiffWithinAt.of_le (by simp : (m : ℕ∞ω) ≤ ∞))
  have hfun : (fun t ↦ f t * (1 - lam * t)) = f * g := rfl
  rw [hfun, hleib]
  have hsplit : Finset.range (m + 1) = insert m (insert (m - 1) (Finset.range (m - 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hzero : ∑ i ∈ Finset.range (m - 1),
      (m.choose i : ℝ) * iteratedDerivWithin i f (Icc 0 xmax) x *
        iteratedDerivWithin (m - i) g (Icc 0 xmax) x = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    obtain ⟨k, hk⟩ : ∃ k, m - i = k + 2 := ⟨m - i - 2, by omega⟩
    rw [hk, hg_der (k + 2)]
    simp
  rw [hzero, add_zero, Nat.sub_self, show m - (m - 1) = 1 by omega, hg_der 0, hg_der 1,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hchoose : m.choose (m - 1) = m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega,
      Nat.choose_one_right]
  rw [hchoose]
  ring

/-- A strictly monotone map `Fin n → Fin n` is the identity. -/
private lemma strictMono_fin_eq_id {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    ∀ i : Fin n, g i = i := by
  have hge : ∀ k (hk : k < n), k ≤ (g ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have hlt : g ⟨k, Nat.lt_of_succ_lt hk⟩ < g ⟨k + 1, hk⟩ := hg (Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 hlt)
  have hle : ∀ d (k : ℕ) (hk : k < n), n - 1 - k = d → (g ⟨k, hk⟩).val ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have := (g ⟨k, hk⟩).isLt
      omega
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < n := by omega
      have h1 := ih (k + 1) hk1 (by omega)
      have hlt : g ⟨k, hk⟩ < g ⟨k + 1, hk1⟩ := hg (Nat.lt_succ_self k)
      have : (g ⟨k, hk⟩).val < (g ⟨k + 1, hk1⟩).val := hlt
      omega
  intro ⟨k, hk⟩
  exact Fin.ext (le_antisymm (hle (n - 1 - k) k hk rfl) (hge k hk))

/-- The only `OrderedFinpartition n` of length `n` is `OrderedFinpartition.atomic n`. -/
private lemma orderedFinpartition_eq_atomic_of_length_eq {n : ℕ} (c : OrderedFinpartition n)
    (hlen : c.length = n) : c = OrderedFinpartition.atomic n := by
  have hall1 : ∀ j : Fin c.length, c.partSize j = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hgt1 : 2 ≤ c.partSize j₀ := by
      have := c.partSize_pos j₀
      omega
    have hcard : Fintype.card ((i : Fin c.length) × Fin (c.partSize i)) = n := by
      simpa only [Fintype.card_fin] using Fintype.card_congr c.equivSigma
    rw [Fintype.card_sigma] at hcard
    simp only [Fintype.card_fin] at hcard
    have h1 : ∑ j ∈ Finset.univ.erase j₀, (1 : ℕ) ≤
        ∑ j ∈ Finset.univ.erase j₀, c.partSize j :=
      Finset.sum_le_sum fun j _ ↦ c.partSize_pos j
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have h2 := Finset.add_sum_erase Finset.univ c.partSize (Finset.mem_univ j₀)
    omega
  have hval : ∀ j : Fin c.length, (c.emb j ⟨0, c.partSize_pos j⟩).val = j.val := by
    let g : Fin n → Fin n := fun i ↦
      c.emb (i.cast hlen.symm) ⟨c.partSize (i.cast hlen.symm) - 1,
        Nat.sub_one_lt_of_lt (c.partSize_pos _)⟩
    have hg_mono : StrictMono g := fun a b hab ↦
      c.parts_strictMono (show a.cast hlen.symm < b.cast hlen.symm from hab)
    have hg_id := strictMono_fin_eq_id hg_mono
    intro j
    have hj := congrArg Fin.val (hg_id (j.cast hlen))
    have hidx : (⟨c.partSize j - 1, Nat.sub_one_lt_of_lt (c.partSize_pos j)⟩ :
        Fin (c.partSize j)) = ⟨0, c.partSize_pos j⟩ := by
      ext; simp [hall1 j]
    simpa [g, hidx] using hj
  rcases c with ⟨len, ps, hps_pos, emb, hemb_mono, hparts_mono, hdisj, hcover⟩
  dsimp only at hlen hall1 hval
  subst hlen
  ext
  · rfl
  · refine Function.hfunext rfl fun a b hab ↦ ?_
    cases eq_of_heq hab
    simpa using hall1 a
  · refine Function.hfunext rfl fun a b hab ↦ ?_
    cases eq_of_heq hab
    refine Function.hfunext (by simp [hall1 a]) fun x y _ ↦ ?_
    have hps_a : ps a = 1 := hall1 a
    have hx_val : x.val = 0 := Nat.lt_one_iff.mp (hps_a ▸ x.isLt)
    have hx0 : x = ⟨0, hps_pos a⟩ := Fin.ext hx_val
    rw [hx0]
    have hval_a : emb a ⟨0, hps_pos a⟩ = a := Fin.ext (hval a)
    exact heq_of_eq (by simpa [OrderedFinpartition.atomic] using hval_a)

/-- **Assertion 4** (Section 2.2, ``): Given `2 ≤ m̄ ≤ N - 10` (`100 ≤ N`) and
already chosen constants `K_prev 1, ..., K_prev (m̄ - 1)` (`≥ 1`), there exists `K_min ≥ 1`
(depending only on `Φ, N, m̄, K_prev 1, ..., K_prev (m̄ - 1)`) such that for any `Km ≥ K_min`, there
exists `δ₄ > 0` for which every smooth curve `f` on `[0, xmax]` (`0 < xmax ≤ δ₄`) satisfying
`SatisfiesCurveBounds N m̄ K xmax f` whose image graph `F` on `[0, Xmax]` already satisfies
`SatisfiesCurveBounds N (m̄ - 1) K Xmax F` also satisfies
`|iteratedDerivWithin m̄ F (Icc 0 Xmax) (X x)| ≤ K m̄ * (X x) ^ (N - m̄)`
for all `x ∈ [0, xmax]`. -/
theorem assertion4 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N mBar : ℕ}
    (hN : 100 ≤ N) (hmBar2 : 2 ≤ mBar) (hmBar_le : mBar ≤ N - 10)
    (hΦ : IsNormalForm Φ U lam (N + 100))
    (K_prev : ℕ → ℝ) (hK_prev : ∀ j, 1 ≤ j → j < mBar → 1 ≤ K_prev j) :
    ∃ K_min : ℝ, 1 ≤ K_min ∧
      ∀ Km ≥ K_min,
        let K : ℕ → ℝ := fun j ↦ if j = mBar then Km else K_prev j
        ∃ δ₄ > 0, Metric.closedBall ((0 : ℝ), (0 : ℝ)) (20 * δ₄) ⊆ U ∧
          ∀ {xmax : ℝ} {f F : ℝ → ℝ}, 0 < xmax → xmax ≤ δ₄ →
            SatisfiesCurveBounds N mBar K xmax f →
            let X := fun t ↦ (Φ (t, f t)).1
            let Y := fun t ↦ (Φ (t, f t)).2
            0 < X xmax →
            MapsTo X (Icc 0 xmax) (Icc 0 (X xmax)) →
            (∀ x ∈ Icc 0 xmax, 1 ≤ derivWithin X (Icc 0 xmax) x ∧ x ≤ X x ∧ X x ≤ 2 * x) →
            (∀ x ∈ Icc 0 xmax, F (X x) = Y x) →
            SatisfiesCurveBounds N (mBar - 1) K (X xmax) F →
            ∀ x ∈ Icc 0 xmax,
              |iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x)| ≤
                K mBar * (X x) ^ (N - mBar) := by
  have hU : IsOpen U := by rw [isNormalForm_def] at hΦ; exact hΦ.1
  have hlam : 0 < lam := by rw [isNormalForm_def] at hΦ; exact hΦ.2.2.1
  obtain ⟨r₀, M, θA, θB, θC, θD, θE, hr₀, hM1, hsub, hA, hB, hC, hD, hE, hEq, _, _⟩ :=
    exists_normalForm_lipschitz_bounds hΦ
  obtain ⟨BA, hBA1, hBA⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hA mBar
  obtain ⟨BB, hBB1, hBB⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hB mBar
  obtain ⟨BC, hBC1, hBC⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hC mBar
  obtain ⟨BD, hBD1, hBD⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hD mBar
  obtain ⟨BE, hBE1, hBE⟩ := exists_iteratedFDeriv_bound_on_closedBall hU hr₀ hsub hE mBar
  let B : ℝ := max M (max BA (max BB (max BC (max BD BE))))
  have hB1 : 1 ≤ B := le_trans hM1 (le_max_left _ _)
  have hBAB : BA ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBBB : BB ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hBCB : BC ≤ B := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)
  have hBDB : BD ≤ B := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hBEB : BE ≤ B := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  let Cθ : ℝ := curveCompBound B mBar
  have hCθ1 : 1 ≤ Cθ := le_trans hB1 (le_curveCompBound B mBar)
  let Kprev_max : ℝ := max 1 ((Finset.range mBar).fold max 0 K_prev)
  have hKprev1 : 1 ≤ Kprev_max := le_max_left _ _
  have hKprev_le : ∀ j < mBar, K_prev j ≤ Kprev_max := fun j hj ↦ by
    refine le_trans ?_ (le_max_right _ _)
    rw [Finset.le_fold_max]
    exact Or.inr ⟨j, Finset.mem_range.mpr hj, le_rfl⟩
  let CX : ℝ := 10 + (2 : ℝ) ^ mBar * (Nat.factorial 3 : ℝ) * Cθ + (2 : ℝ) ^ mBar * Cθ
  have hCX1 : 1 ≤ CX := by
    dsimp only [CX]
    have hnn : 0 ≤ (2 : ℝ) ^ mBar * (Nat.factorial 3 : ℝ) * Cθ + (2 : ℝ) ^ mBar * Cθ := by
      positivity
    linarith
  let C_err2 : ℝ := (Fintype.card (OrderedFinpartition mBar) : ℝ) *
    (Kprev_max * (2 : ℝ) ^ (N - mBar + 1)) * CX ^ mBar
  have hCerr2_nn : 0 ≤ C_err2 := by positivity
  let C₄ : ℝ := 1 + C_err2 + lam * (mBar : ℝ) * Kprev_max
  have hC4_pos : 0 < C₄ := by positivity
  let K_min : ℝ := max 1 (C₄ / lam)
  refine ⟨K_min, le_max_left _ _, fun Km hKm ↦ ?_⟩
  dsimp only
  set K : ℕ → ℝ := fun j ↦ if j = mBar then Km else K_prev j
  have hKm1 : 1 ≤ Km := (le_max_left _ _).trans hKm
  have hK_ge1 : ∀ j, 1 ≤ j → j ≤ mBar → 1 ≤ K j := by
    intro j hj1 hjm
    dsimp only [K]
    split_ifs with h
    · exact hKm1
    · exact hK_prev j hj1 (by omega)
  have hK_max : ∀ j, 1 ≤ j → j ≤ mBar → K j ≤ max Km Kprev_max := by
    intro j _ hjm
    dsimp only [K]
    split_ifs with h
    · exact le_max_left _ _
    · exact (hKprev_le j (by omega)).trans (le_max_right _ _)
  let Kmax : ℝ := max Km Kprev_max
  have hKmax1 : 1 ≤ Kmax := le_trans hKm1 (le_max_left _ _)
  let E1_coeff : ℝ :=
    (2 : ℝ) ^ mBar * ((2 : ℝ) ^ mBar * Kmax * Kmax) * Cθ +
    (2 : ℝ) ^ mBar * ((2 : ℝ) ^ mBar * Kmax * (Nat.factorial 2 : ℝ)) * Cθ +
    (2 : ℝ) ^ mBar * (Nat.factorial (N + 100) : ℝ) * Cθ + 1
  have hE1_pos : 0 < E1_coeff := by positivity
  let δ₄ : ℝ := min (min (r₀ / 20) (1 / 100))
    (min (1 / (2 * Kmax)) (min (1 / E1_coeff) (1 / (2 * lam))))
  have hδ₄_pos : 0 < δ₄ := by
    refine lt_min (lt_min (by linarith) (by norm_num))
      (lt_min (div_pos one_pos (by positivity))
        (lt_min (div_pos one_pos hE1_pos) (div_pos one_pos (by positivity))))
  have h20δ₄ : 20 * δ₄ ≤ r₀ := by
    have : δ₄ ≤ r₀ / 20 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ₄_small : δ₄ ≤ 1 / 100 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₄_K : Kmax * δ₄ ≤ 1 / 2 := by
    have h1 : δ₄ ≤ 1 / (2 * Kmax) := (min_le_right _ _).trans (min_le_left _ _)
    calc Kmax * δ₄ ≤ Kmax * (1 / (2 * Kmax)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp [show Kmax ≠ 0 by linarith]
  have hδ₄_E1 : E1_coeff * δ₄ ≤ 1 := by
    have h1 : δ₄ ≤ 1 / E1_coeff :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    calc E1_coeff * δ₄ ≤ E1_coeff * (1 / E1_coeff) := mul_le_mul_of_nonneg_left h1 hE1_pos.le
      _ = 1 := by field_simp [hE1_pos.ne']
  have hδ₄_lam : lam * δ₄ ≤ 1 / 2 := by
    have h1 : δ₄ ≤ 1 / (2 * lam) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    calc lam * δ₄ ≤ lam * (1 / (2 * lam)) := mul_le_mul_of_nonneg_left h1 hlam.le
      _ = 1 / 2 := by field_simp [hlam.ne']
  refine ⟨δ₄, hδ₄_pos, (Metric.closedBall_subset_closedBall h20δ₄).trans hsub, ?_⟩
  intro xmax f F hxmax_pos hxmax_le hf
  set X : ℝ → ℝ := fun t ↦ (Φ (t, f t)).1
  set Y : ℝ → ℝ := fun t ↦ (Φ (t, f t)).2
  intro hXmax_pos hmapsX hX_bnds hFX_eq hF_prev x hx
  have hf_un := (satisfiesCurveBounds_def N mBar K xmax f).mp hf
  have hFp_un := (satisfiesCurveBounds_def N (mBar - 1) K (X xmax) F).mp hF_prev
  have hx0 : 0 ≤ x := hx.1
  have hx_le : x ≤ δ₄ := hx.2.trans hxmax_le
  have hx1 : x ≤ 1 / 100 := hx_le.trans hδ₄_small
  have hx_lt1 : x < 1 := by linarith
  have hxmax1 : xmax ≤ 1 / 100 := hxmax_le.trans hδ₄_small
  have huniq : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax_pos
  have huniqX : UniqueDiffOn ℝ (Icc 0 (X xmax)) := uniqueDiffOn_Icc hXmax_pos
  have hγ_ball : ∀ t ∈ Icc 0 xmax, (t, f t) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
    intro t ht
    rw [Metric.mem_closedBall, show dist (t, f t) (0, 0) = ‖(t, f t)‖ from dist_zero_right (t, f t),
      Prod.norm_def, max_le_iff]
    have ht_lt1 : t < 1 := by linarith [ht.2.trans hxmax_le]
    have htN : t ^ N ≤ t :=
      (pow_le_pow_of_le_one ht.1 ht_lt1.le (by omega : 1 ≤ N)).trans_eq (pow_one t)
    constructor
    · rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]
    · rw [Real.norm_eq_abs]; linarith [hf_un.2.1 t ht, ht.2]
  have hγ_U : ∀ t ∈ Icc 0 xmax, (t, f t) ∈ U := fun t ht ↦ hsub (hγ_ball t ht)
  have hγ_cd : ContDiffOn ℝ ∞ (fun t ↦ (t, f t)) (Icc 0 xmax) := contDiffOn_id.prodMk hf_un.1
  have hX_cd : ContDiffOn ℝ ∞ X (Icc 0 xmax) :=
    contDiff_fst.comp_contDiffOn (hΦ.contDiffOn.comp hγ_cd hγ_U)
  have hK_small : ∀ j, 1 ≤ j → j ≤ mBar → K j * xmax ^ 10 ≤ 1 := by
    intro j hj1 hjm
    have hKj : K j ≤ Kmax := hK_max j hj1 hjm
    have hpow : xmax ^ 10 ≤ xmax :=
      (pow_le_pow_of_le_one hxmax_pos.le (by linarith) (by omega : 1 ≤ 10)).trans_eq (pow_one xmax)
    calc K j * xmax ^ 10 ≤ Kmax * xmax :=
          mul_le_mul hKj hpow (pow_nonneg hxmax_pos.le 10) (by linarith)
      _ ≤ Kmax * δ₄ := mul_le_mul_of_nonneg_left hxmax_le (by linarith)
      _ ≤ 1 := by linarith
  have hθ_deriv_bnd : ∀ (θ : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ θ U →
      (∀ k ≤ mBar, ∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀, ‖iteratedFDeriv ℝ k θ p‖ ≤ B) →
      ∀ p ≤ mBar, ∀ t ∈ Icc 0 xmax,
        |iteratedDerivWithin p (fun s ↦ θ (s, f s)) (Icc 0 xmax) t| ≤ Cθ :=
    fun θ hθ hθB p hp t ht ↦
      iteratedDerivWithin_comp_curve_bound hU hsub hθ hB1 hθB (by omega : mBar + 10 ≤ N)
        hxmax_pos (le_min (by linarith) (by linarith)) hK_ge1 hf hK_small hp ht
  have hA_bnd : ∀ p ≤ mBar, ∀ t ∈ Icc 0 xmax,
      |iteratedDerivWithin p (fun s ↦ θA (s, f s)) (Icc 0 xmax) t| ≤ Cθ :=
    hθ_deriv_bnd θA hA (fun k hk p hp ↦ (hBA k hk p hp).trans hBAB)
  have hB_bnd : ∀ p ≤ mBar, ∀ t ∈ Icc 0 xmax,
      |iteratedDerivWithin p (fun s ↦ θB (s, f s)) (Icc 0 xmax) t| ≤ Cθ :=
    hθ_deriv_bnd θB hB (fun k hk p hp ↦ (hBB k hk p hp).trans hBBB)
  have hC_bnd : ∀ p ≤ mBar, ∀ t ∈ Icc 0 xmax,
      |iteratedDerivWithin p (fun s ↦ θC (s, f s)) (Icc 0 xmax) t| ≤ Cθ :=
    hθ_deriv_bnd θC hC (fun k hk p hp ↦ (hBC k hk p hp).trans hBCB)
  have hD_bnd : ∀ p ≤ mBar, ∀ t ∈ Icc 0 xmax,
      |iteratedDerivWithin p (fun s ↦ θD (s, f s)) (Icc 0 xmax) t| ≤ Cθ :=
    hθ_deriv_bnd θD hD (fun k hk p hp ↦ (hBD k hk p hp).trans hBDB)
  have hE_bnd : ∀ p ≤ mBar, ∀ t ∈ Icc 0 xmax,
      |iteratedDerivWithin p (fun s ↦ θE (s, f s)) (Icc 0 xmax) t| ≤ Cθ :=
    hθ_deriv_bnd θE hE (fun k hk p hp ↦ (hBE k hk p hp).trans hBEB)
  have hf_kmax : ∀ j ≤ mBar, ∀ t ∈ Icc 0 xmax,
      |iteratedDerivWithin j f (Icc 0 xmax) t| ≤ Kmax * t ^ (N - j) := by
    intro j hj t ht
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [iteratedDerivWithin_zero, Nat.sub_zero]
      exact (hf_un.2.1 t ht).trans (le_mul_of_one_le_left (pow_nonneg ht.1 N) hKmax1)
    · exact (hf_un.2.2 j hj1 hj t ht).trans
        (mul_le_mul_of_nonneg_right (hK_max j hj1 hj) (pow_nonneg ht.1 _))
  have hf_le1 : ∀ j ≤ mBar, ∀ t ∈ Icc 0 xmax,
      |iteratedDerivWithin j f (Icc 0 xmax) t| ≤ 1 := by
    intro j hj t ht
    have h1 := hf_kmax j hj t ht
    have ht_lt1 : t < 1 := by linarith [ht.2.trans hxmax_le]
    have hpow : t ^ (N - j) ≤ t :=
      (pow_le_pow_of_le_one ht.1 ht_lt1.le (by omega : 1 ≤ N - j)).trans_eq (pow_one t)
    calc |iteratedDerivWithin j f (Icc 0 xmax) t| ≤ Kmax * t ^ (N - j) := h1
      _ ≤ Kmax * t := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ ≤ Kmax * δ₄ := mul_le_mul_of_nonneg_left (ht.2.trans hxmax_le) (by linarith)
      _ ≤ 1 := by linarith
  -- Step 1: Bound `|iteratedDerivWithin r X (Icc 0 xmax) x| ≤ CX` for `1 ≤ r ≤ mBar`.
  have hX_der_bnd : ∀ r, 1 ≤ r → r ≤ mBar →
      |iteratedDerivWithin r X (Icc 0 xmax) x| ≤ CX := by
    intro r hr1 hrm
    have hX_eq : EqOn X (fun t ↦ (t + t ^ 2) + (t ^ 3 * θA (t, f t) + f t * θB (t, f t)))
        (Icc 0 xmax) := fun t ht ↦ by
      have h := (hEq (t, f t) (hγ_U t ht)).1
      dsimp only [X]; linarith
    rw [iteratedDerivWithin_congr hX_eq hx]
    have hcd_poly : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t + t ^ 2) (Icc 0 xmax) :=
      contDiffOn_id.add (contDiffOn_id.pow 2)
    have hcd_t3 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ 3) (Icc 0 xmax) := contDiffOn_id.pow 3
    have hcd_A : ContDiffOn ℝ ∞ (fun t ↦ θA (t, f t)) (Icc 0 xmax) := hA.comp hγ_cd hγ_U
    have hcd_B : ContDiffOn ℝ ∞ (fun t ↦ θB (t, f t)) (Icc 0 xmax) := hB.comp hγ_cd hγ_U
    have hadd1 := iteratedDerivWithin_add (𝕜 := ℝ) (s := Icc 0 xmax) (n := r) hx huniq
      ((hcd_poly x hx).of_le (by simp : (r : ℕ∞ω) ≤ ∞))
      ((((hcd_t3.mul hcd_A).add (hf_un.1.mul hcd_B)) x hx).of_le (by simp : (r : ℕ∞ω) ≤ ∞))
    have hadd2 := iteratedDerivWithin_add (𝕜 := ℝ) (s := Icc 0 xmax) (n := r) hx huniq
      (((hcd_t3.mul hcd_A) x hx).of_le (by simp : (r : ℕ∞ω) ≤ ∞))
      (((hf_un.1.mul hcd_B) x hx).of_le (by simp : (r : ℕ∞ω) ≤ ∞))
    have hpoly_bnd : |iteratedDerivWithin r (fun t : ℝ ↦ t + t ^ 2) (Icc 0 xmax) x| ≤ 10 := by
      have haddp := iteratedDerivWithin_add (𝕜 := ℝ) (s := Icc 0 xmax) (n := r) hx huniq
        ((contDiffOn_id x hx).of_le (by simp : (r : ℕ∞ω) ≤ ∞))
        (((contDiffOn_id.pow 2) x hx).of_le (by simp : (r : ℕ∞ω) ≤ ∞))
      have hp1 : |iteratedDerivWithin r (fun t : ℝ ↦ t ^ 1) (Icc 0 xmax) x| ≤ 1 := by
        have h := abs_iteratedDerivWithin_pow_le hxmax_pos 1 r hx
        have hpow : x ^ (1 - r) ≤ 1 := pow_le_one₀ hx0 hx_lt1.le
        simpa using h.trans (mul_le_of_le_one_right (by norm_num) hpow)
      have hp2 : |iteratedDerivWithin r (fun t : ℝ ↦ t ^ 2) (Icc 0 xmax) x| ≤ 2 := by
        have h := abs_iteratedDerivWithin_pow_le hxmax_pos 2 r hx
        have hpow : x ^ (2 - r) ≤ 1 := pow_le_one₀ hx0 hx_lt1.le
        simpa [Nat.factorial_two] using h.trans (mul_le_of_le_one_right (by norm_num) hpow)
      have hid_eq : (id : ℝ → ℝ) = (fun t : ℝ ↦ t ^ 1) := by ext t; simp
      have hp1' : |iteratedDerivWithin r (fun t : ℝ ↦ t) (Icc 0 xmax) x| ≤ 1 := by
        simpa only [pow_one] using hp1
      change |iteratedDerivWithin r (id + fun y ↦ id y ^ 2) (Icc 0 xmax) x| ≤ 10
      rw [haddp, hid_eq]
      simp only [pow_one]
      exact (abs_add_le _ _).trans (by linarith)
    have ht3A_bnd : |iteratedDerivWithin r (fun t ↦ t ^ 3 * θA (t, f t)) (Icc 0 xmax) x| ≤
        (2 : ℝ) ^ mBar * (Nat.factorial 3 : ℝ) * Cθ := by
      have hCθ_nn : 0 ≤ Cθ := by linarith
      have h := abs_iteratedDerivWithin_mul_pow_bound (a := 0) (b := 0) (p := r)
        hxmax_pos (by linarith) hcd_t3 hcd_A (Nat.cast_nonneg _) hCθ_nn
        (fun j _ t ht ↦ by
          have h1 := abs_iteratedDerivWithin_pow_le hxmax_pos 3 j ht
          have ht_le1 : t ≤ 1 := by linarith [ht.2.trans hxmax_le]
          have hpow : t ^ (3 - j) ≤ 1 := pow_le_one₀ ht.1 ht_le1
          simpa using h1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hpow))
        (fun j hj t ht ↦ by simpa using hA_bnd j (hj.trans hrm) t ht) hx
      simp only [Nat.zero_add, Nat.zero_sub, pow_zero, mul_one] at h
      have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ mBar := pow_le_pow_right₀ (by norm_num) hrm
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2r (Nat.cast_nonneg _))
        hCθ_nn)
    have hfB_bnd : |iteratedDerivWithin r (fun t ↦ f t * θB (t, f t)) (Icc 0 xmax) x| ≤
        (2 : ℝ) ^ mBar * Cθ := by
      have hCθ_nn : 0 ≤ Cθ := by linarith
      have h := abs_iteratedDerivWithin_mul_pow_bound (a := 0) (b := 0) (p := r)
        hxmax_pos (by linarith) hf_un.1 hcd_B zero_le_one hCθ_nn
        (fun j hj t ht ↦ by simpa using hf_le1 j (hj.trans hrm) t ht)
        (fun j hj t ht ↦ by simpa using hB_bnd j (hj.trans hrm) t ht) hx
      simp only [Nat.zero_add, Nat.zero_sub, pow_zero, mul_one] at h
      have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ mBar := pow_le_pow_right₀ (by norm_num) hrm
      exact h.trans (mul_le_mul_of_nonneg_right h2r hCθ_nn)
    change |iteratedDerivWithin r
      ((fun t : ℝ ↦ t + t ^ 2) + (fun t ↦ t ^ 3 * θA (t, f t) + f t * θB (t, f t)))
      (Icc 0 xmax) x| ≤ CX
    have hsplit_top :
        iteratedDerivWithin r
          ((fun t : ℝ ↦ t + t ^ 2) + (fun t ↦ t ^ 3 * θA (t, f t) + f t * θB (t, f t)))
          (Icc 0 xmax) x =
        iteratedDerivWithin r (fun t : ℝ ↦ t + t ^ 2) (Icc 0 xmax) x +
          (iteratedDerivWithin r (fun t ↦ t ^ 3 * θA (t, f t)) (Icc 0 xmax) x +
            iteratedDerivWithin r (fun t ↦ f t * θB (t, f t)) (Icc 0 xmax) x) := by
      rw [hadd1]
      change iteratedDerivWithin r (fun t : ℝ ↦ t + t ^ 2) (Icc 0 xmax) x +
        iteratedDerivWithin r ((fun t ↦ t ^ 3 * θA (t, f t)) + (fun t ↦ f t * θB (t, f t)))
          (Icc 0 xmax) x = _
      rw [hadd2]
    rw [hsplit_top]
    calc |iteratedDerivWithin r (fun t : ℝ ↦ t + t ^ 2) (Icc 0 xmax) x +
            (iteratedDerivWithin r (fun t ↦ t ^ 3 * θA (t, f t)) (Icc 0 xmax) x +
              iteratedDerivWithin r (fun t ↦ f t * θB (t, f t)) (Icc 0 xmax) x)|
        ≤ |iteratedDerivWithin r (fun t : ℝ ↦ t + t ^ 2) (Icc 0 xmax) x| +
          |iteratedDerivWithin r (fun t ↦ t ^ 3 * θA (t, f t)) (Icc 0 xmax) x +
            iteratedDerivWithin r (fun t ↦ f t * θB (t, f t)) (Icc 0 xmax) x| := abs_add_le _ _
      _ ≤ |iteratedDerivWithin r (fun t : ℝ ↦ t + t ^ 2) (Icc 0 xmax) x| +
          (|iteratedDerivWithin r (fun t ↦ t ^ 3 * θA (t, f t)) (Icc 0 xmax) x| +
            |iteratedDerivWithin r (fun t ↦ f t * θB (t, f t)) (Icc 0 xmax) x|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ ≤ 10 + ((2 : ℝ) ^ mBar * (Nat.factorial 3 : ℝ) * Cθ + (2 : ℝ) ^ mBar * Cθ) :=
          add_le_add hpoly_bnd (add_le_add ht3A_bnd hfB_bnd)
      _ = CX := by dsimp only [CX]; ring
  -- Step 2: Equation `(\ref{eqn:Smiley1})`.
  have hSmiley1 :
      |iteratedDerivWithin mBar Y (Icc 0 xmax) x -
        (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
          lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x)| ≤
      x ^ (N - mBar + 1) := by
    have hY_split : EqOn Y
        (fun t ↦ -(f t * (1 - lam * t)) +
          (-(f t * f t * θC (t, f t)) + -(f t * t ^ 2 * θD (t, f t)) +
            t ^ (N + 100) * θE (t, f t))) (Icc 0 xmax) := fun t ht ↦ by
      have h := (hEq (t, f t) (hγ_U t ht)).2
      dsimp only [Y]; linarith
    have hcd_C : ContDiffOn ℝ ∞ (fun t ↦ θC (t, f t)) (Icc 0 xmax) := hC.comp hγ_cd hγ_U
    have hcd_D : ContDiffOn ℝ ∞ (fun t ↦ θD (t, f t)) (Icc 0 xmax) := hD.comp hγ_cd hγ_U
    have hcd_E : ContDiffOn ℝ ∞ (fun t ↦ θE (t, f t)) (Icc 0 xmax) := hE.comp hγ_cd hγ_U
    have hcd_t2 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ 2) (Icc 0 xmax) := contDiffOn_id.pow 2
    have hcd_tN : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ (N + 100)) (Icc 0 xmax) :=
      contDiffOn_id.pow (N + 100)
    have hcd_main : ContDiffOn ℝ ∞ (fun t ↦ f t * (1 - lam * t)) (Icc 0 xmax) :=
      hf_un.1.mul (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
    have hcd_T1 : ContDiffOn ℝ ∞ (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) :=
      (hf_un.1.mul hf_un.1).mul hcd_C
    have hcd_T2 : ContDiffOn ℝ ∞ (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) :=
      (hf_un.1.mul hcd_t2).mul hcd_D
    have hcd_T3 : ContDiffOn ℝ ∞ (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) :=
      hcd_tN.mul hcd_E
    rw [iteratedDerivWithin_congr hY_split hx]
    have hadd0 := iteratedDerivWithin_add (𝕜 := ℝ) (s := Icc 0 xmax) (n := mBar) hx huniq
      ((hcd_main.neg x hx).of_le (by simp : (mBar : ℕ∞ω) ≤ ∞))
      ((((hcd_T1.neg.add hcd_T2.neg).add hcd_T3) x hx).of_le (by simp : (mBar : ℕ∞ω) ≤ ∞))
    have hadd1 := iteratedDerivWithin_add (𝕜 := ℝ) (s := Icc 0 xmax) (n := mBar) hx huniq
      (((hcd_T1.neg.add hcd_T2.neg) x hx).of_le (by simp : (mBar : ℕ∞ω) ≤ ∞))
      ((hcd_T3 x hx).of_le (by simp : (mBar : ℕ∞ω) ≤ ∞))
    have hadd2 := iteratedDerivWithin_add (𝕜 := ℝ) (s := Icc 0 xmax) (n := mBar) hx huniq
      ((hcd_T1.neg x hx).of_le (by simp : (mBar : ℕ∞ω) ≤ ∞))
      ((hcd_T2.neg x hx).of_le (by simp : (mBar : ℕ∞ω) ≤ ∞))
    have hneg0 : iteratedDerivWithin mBar (fun t ↦ -(f t * (1 - lam * t))) (Icc 0 xmax) x =
        -iteratedDerivWithin mBar (fun t ↦ f t * (1 - lam * t)) (Icc 0 xmax) x :=
      iteratedDerivWithin_fun_neg (fun t ↦ f t * (1 - lam * t))
    have hneg1 : iteratedDerivWithin mBar (fun t ↦ -(f t * f t * θC (t, f t))) (Icc 0 xmax) x =
        -iteratedDerivWithin mBar (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) x :=
      iteratedDerivWithin_fun_neg (fun t ↦ f t * f t * θC (t, f t))
    have hneg2 : iteratedDerivWithin mBar (fun t ↦ -(f t * t ^ 2 * θD (t, f t))) (Icc 0 xmax) x =
        -iteratedDerivWithin mBar (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) x :=
      iteratedDerivWithin_fun_neg (fun t ↦ f t * t ^ 2 * θD (t, f t))
    have hmain_eq := iteratedDerivWithin_mul_one_sub_lam (lam := lam)
      hxmax_pos (by omega : 1 ≤ mBar) hf_un.1 hx
    have hT1 : |iteratedDerivWithin mBar (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) x| ≤
        ((2 : ℝ) ^ mBar * ((2 : ℝ) ^ mBar * Kmax * Kmax) * Cθ) * x ^ (N - mBar + 2) := by
      have hCθ_nn : 0 ≤ Cθ := by linarith
      have hff : ∀ j ≤ mBar, ∀ t ∈ Icc 0 xmax,
          |iteratedDerivWithin j (fun s ↦ f s * f s) (Icc 0 xmax) t| ≤
            ((2 : ℝ) ^ mBar * Kmax * Kmax) * t ^ (2 * N - j) := by
        intro j hj t ht
        have h := abs_iteratedDerivWithin_mul_pow_bound (a := N) (b := N) (p := j)
          hxmax_pos (by linarith) hf_un.1 hf_un.1 (by linarith) (by linarith)
          (fun i hi s hs ↦ hf_kmax i (hi.trans hj) s hs)
          (fun i hi s hs ↦ hf_kmax i (hi.trans hj) s hs) ht
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ mBar := pow_le_pow_right₀ (by norm_num) hj
        have hNN : N + N = 2 * N := by omega
        rw [hNN] at h
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j (by linarith)) (by linarith))
          (pow_nonneg ht.1 _))
      have h := abs_iteratedDerivWithin_mul_pow_bound (a := 2 * N) (b := 0) (p := mBar)
        hxmax_pos (by linarith) (hf_un.1.mul hf_un.1) hcd_C (by positivity) hCθ_nn
        hff (fun j hj t ht ↦ by simpa using hC_bnd j hj t ht) hx
      simp only [Nat.add_zero] at h
      have hpow : x ^ (2 * N - mBar) ≤ x ^ (N - mBar + 2) :=
        pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
      exact h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hT2 : |iteratedDerivWithin mBar (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) x| ≤
        ((2 : ℝ) ^ mBar * ((2 : ℝ) ^ mBar * Kmax * (Nat.factorial 2 : ℝ)) * Cθ) *
          x ^ (N - mBar + 2) := by
      have hCθ_nn : 0 ≤ Cθ := by linarith
      have hft2 : ∀ j ≤ mBar, ∀ t ∈ Icc 0 xmax,
          |iteratedDerivWithin j (fun s ↦ f s * s ^ 2) (Icc 0 xmax) t| ≤
            ((2 : ℝ) ^ mBar * Kmax * (Nat.factorial 2 : ℝ)) * t ^ (N + 2 - j) := by
        intro j hj t ht
        have h := abs_iteratedDerivWithin_mul_pow_bound (a := N) (b := 2) (p := j)
          hxmax_pos (by linarith) hf_un.1 hcd_t2 (by linarith) (Nat.cast_nonneg _)
          (fun i hi s hs ↦ hf_kmax i (hi.trans hj) s hs)
          (fun i _ s hs ↦ abs_iteratedDerivWithin_pow_le hxmax_pos 2 i hs) ht
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ mBar := pow_le_pow_right₀ (by norm_num) hj
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j (by linarith))
            (Nat.cast_nonneg _)) (pow_nonneg ht.1 _))
      have h := abs_iteratedDerivWithin_mul_pow_bound (a := N + 2) (b := 0) (p := mBar)
        hxmax_pos (by linarith) (hf_un.1.mul hcd_t2) hcd_D (by positivity) hCθ_nn
        hft2 (fun j hj t ht ↦ by simpa using hD_bnd j hj t ht) hx
      simp only [Nat.add_zero] at h
      have hpow_eq : N + 2 - mBar = N - mBar + 2 := by omega
      rwa [hpow_eq] at h
    have hT3 : |iteratedDerivWithin mBar (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) x| ≤
        ((2 : ℝ) ^ mBar * (Nat.factorial (N + 100) : ℝ) * Cθ) * x ^ (N - mBar + 2) := by
      have hCθ_nn : 0 ≤ Cθ := by linarith
      have h := abs_iteratedDerivWithin_mul_pow_bound (a := N + 100) (b := 0) (p := mBar)
        hxmax_pos (by linarith) hcd_tN hcd_E (Nat.cast_nonneg _) hCθ_nn
        (fun j _ t ht ↦ abs_iteratedDerivWithin_pow_le hxmax_pos (N + 100) j ht)
        (fun j hj t ht ↦ by simpa using hE_bnd j hj t ht) hx
      simp only [Nat.add_zero] at h
      have hpow : x ^ (N + 100 - mBar) ≤ x ^ (N - mBar + 2) :=
        pow_le_pow_of_le_one hx0 hx_lt1.le (by omega)
      exact h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hdiff_eq :
        iteratedDerivWithin mBar
          ((fun t ↦ -(f t * (1 - lam * t))) +
            (((fun t ↦ -(f t * f t * θC (t, f t))) + (fun t ↦ -(f t * t ^ 2 * θD (t, f t)))) +
              (fun t ↦ t ^ (N + 100) * θE (t, f t)))) (Icc 0 xmax) x -
          (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
            lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x) =
        (-iteratedDerivWithin mBar (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) x +
          -iteratedDerivWithin mBar (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) x) +
          iteratedDerivWithin mBar (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) x := by
      calc iteratedDerivWithin mBar
              ((fun t ↦ -(f t * (1 - lam * t))) +
                (((fun t ↦ -(f t * f t * θC (t, f t))) +
                    (fun t ↦ -(f t * t ^ 2 * θD (t, f t)))) +
                  (fun t ↦ t ^ (N + 100) * θE (t, f t)))) (Icc 0 xmax) x -
            (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
              lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x)
          = (iteratedDerivWithin mBar (fun t ↦ -(f t * (1 - lam * t))) (Icc 0 xmax) x +
              iteratedDerivWithin mBar
                (((fun t ↦ -(f t * f t * θC (t, f t))) +
                    (fun t ↦ -(f t * t ^ 2 * θD (t, f t)))) +
                  (fun t ↦ t ^ (N + 100) * θE (t, f t))) (Icc 0 xmax) x) -
            (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
              lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x) := by
              rw [show ((fun t ↦ -(f t * (1 - lam * t))) +
                    (((fun t ↦ -(f t * f t * θC (t, f t))) +
                        (fun t ↦ -(f t * t ^ 2 * θD (t, f t)))) +
                      (fun t ↦ t ^ (N + 100) * θE (t, f t)))) =
                  (fun t ↦ -(f t * (1 - lam * t))) +
                    (fun t ↦ -(f t * f t * θC (t, f t)) + -(f t * t ^ 2 * θD (t, f t)) +
                      t ^ (N + 100) * θE (t, f t)) from rfl, hadd0]
              rfl
        _ = (iteratedDerivWithin mBar (fun t ↦ -(f t * (1 - lam * t))) (Icc 0 xmax) x +
              ((iteratedDerivWithin mBar (fun t ↦ -(f t * f t * θC (t, f t))) (Icc 0 xmax) x +
                  iteratedDerivWithin mBar (fun t ↦ -(f t * t ^ 2 * θD (t, f t))) (Icc 0 xmax) x) +
                iteratedDerivWithin mBar (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) x)) -
            (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
              lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x) := by
              rw [show (((fun t ↦ -(f t * f t * θC (t, f t))) +
                    (fun t ↦ -(f t * t ^ 2 * θD (t, f t)))) +
                  (fun t ↦ t ^ (N + 100) * θE (t, f t))) =
                  (fun t ↦ -(f t * f t * θC (t, f t)) + -(f t * t ^ 2 * θD (t, f t))) +
                    (fun t ↦ t ^ (N + 100) * θE (t, f t)) from rfl, hadd1]
              rw [show (fun t ↦ -(f t * f t * θC (t, f t)) + -(f t * t ^ 2 * θD (t, f t))) =
                  (fun t ↦ -(f t * f t * θC (t, f t))) +
                    (fun t ↦ -(f t * t ^ 2 * θD (t, f t))) from rfl, hadd2]
        _ = (-iteratedDerivWithin mBar (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) x +
              -iteratedDerivWithin mBar (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) x) +
              iteratedDerivWithin mBar (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) x := by
              rw [hneg0, hneg1, hneg2, hmain_eq]
              ring
    change |iteratedDerivWithin mBar
      ((fun t ↦ -(f t * (1 - lam * t))) +
        (((fun t ↦ -(f t * f t * θC (t, f t))) + (fun t ↦ -(f t * t ^ 2 * θD (t, f t)))) +
          (fun t ↦ t ^ (N + 100) * θE (t, f t)))) (Icc 0 xmax) x - _| ≤ _
    rw [hdiff_eq]
    have htri : |(-iteratedDerivWithin mBar (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) x +
          -iteratedDerivWithin mBar (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) x) +
          iteratedDerivWithin mBar (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) x| ≤
        |iteratedDerivWithin mBar (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) x| +
        |iteratedDerivWithin mBar (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) x| +
        |iteratedDerivWithin mBar (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) x| := by
      have h1 : |(-iteratedDerivWithin mBar (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) x +
            -iteratedDerivWithin mBar (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) x) +
            iteratedDerivWithin mBar (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) x| ≤
          |-iteratedDerivWithin mBar (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) x| +
          |-iteratedDerivWithin mBar (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) x| +
          |iteratedDerivWithin mBar (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      simpa only [abs_neg] using h1
    have hpow_step : x ^ (N - mBar + 2) = x * x ^ (N - mBar + 1) := by
      rw [← pow_succ', show N - mBar + 1 + 1 = N - mBar + 2 by omega]
    have hE1_x : E1_coeff * x ≤ 1 :=
      (mul_le_mul_of_nonneg_left hx_le hE1_pos.le).trans hδ₄_E1
    calc |(-iteratedDerivWithin mBar (fun t ↦ f t * f t * θC (t, f t)) (Icc 0 xmax) x +
            -iteratedDerivWithin mBar (fun t ↦ f t * t ^ 2 * θD (t, f t)) (Icc 0 xmax) x) +
            iteratedDerivWithin mBar (fun t ↦ t ^ (N + 100) * θE (t, f t)) (Icc 0 xmax) x|
        ≤ E1_coeff * x ^ (N - mBar + 2) := by
          refine htri.trans ?_
          have hnn : 0 ≤ x ^ (N - mBar + 2) := pow_nonneg hx0 _
          dsimp only [E1_coeff]
          linarith
      _ = (E1_coeff * x) * x ^ (N - mBar + 1) := by rw [hpow_step]; ring
      _ ≤ 1 * x ^ (N - mBar + 1) := mul_le_mul_of_nonneg_right hE1_x (pow_nonneg hx0 _)
      _ = x ^ (N - mBar + 1) := one_mul _
  -- Step 3: Equation `(\ref{eqn:Smiley2})` via Faà di Bruno on `F ∘ X = Y`.
  have hSmiley2 :
      |iteratedDerivWithin mBar Y (Icc 0 xmax) x -
        iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
          (derivWithin X (Icc 0 xmax) x) ^ mBar| ≤
      C_err2 * x ^ (N - mBar + 1) := by
    have hFX_congr : EqOn Y (F ∘ X) (Icc 0 xmax) := fun t ht ↦ (hFX_eq t ht).symm
    rw [iteratedDerivWithin_congr hFX_congr hx]
    have hfaa := iteratedDerivWithin_comp_eq_sum_orderedFinpartition
      (𝕜 := ℝ) (g := F) (f := X) (s := Icc 0 xmax) (t := Icc 0 (X xmax)) (x := x)
      (n := ∞) (i := mBar) (hFp_un.1 (X x) (hmapsX hx)) (hX_cd x hx)
      huniqX huniq hx hmapsX (by simp)
    rw [hfaa]
    let c0 : OrderedFinpartition mBar := OrderedFinpartition.atomic mBar
    have hc0_term :
        iteratedDerivWithin c0.length F (Icc 0 (X xmax)) (X x) *
          ∏ j : Fin c0.length, iteratedDerivWithin (c0.partSize j) X (Icc 0 xmax) x =
        iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
          (derivWithin X (Icc 0 xmax) x) ^ mBar := by
      simp only [c0, OrderedFinpartition.atomic_length, OrderedFinpartition.atomic_partSize,
        iteratedDerivWithin_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsplit_sum :
        (∑ c : OrderedFinpartition mBar,
            iteratedDerivWithin c.length F (Icc 0 (X xmax)) (X x) *
              ∏ j : Fin c.length, iteratedDerivWithin (c.partSize j) X (Icc 0 xmax) x) -
          iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
            (derivWithin X (Icc 0 xmax) x) ^ mBar =
        ∑ c ∈ Finset.univ.erase c0,
          iteratedDerivWithin c.length F (Icc 0 (X xmax)) (X x) *
            ∏ j : Fin c.length, iteratedDerivWithin (c.partSize j) X (Icc 0 xmax) x := by
      rw [← hc0_term, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0)]
      ring
    rw [hsplit_sum]
    have hne_len : ∀ c : OrderedFinpartition mBar, c ≠ c0 → 1 ≤ c.length ∧ c.length ≤ mBar - 1 := by
      intro c hc
      have hlen_le : c.length ≤ mBar := c.length_le
      have hlen_pos : 1 ≤ c.length := c.length_pos (by omega)
      refine ⟨hlen_pos, ?_⟩
      by_contra hge
      have hlen_eq : c.length = mBar := by omega
      exact hc (orderedFinpartition_eq_atomic_of_length_eq c hlen_eq)
    have hX_le2x : X x ≤ 2 * x := (hX_bnds x hx).2.2
    have hX_ge0 : 0 ≤ X x := hx0.trans (hX_bnds x hx).2.1
    have hX_le1 : X x ≤ 1 := by linarith
    have hterm_bnd : ∀ c ∈ Finset.univ.erase c0,
        |iteratedDerivWithin c.length F (Icc 0 (X xmax)) (X x) *
          ∏ j : Fin c.length, iteratedDerivWithin (c.partSize j) X (Icc 0 xmax) x| ≤
        (Kprev_max * (2 : ℝ) ^ (N - mBar + 1)) * CX ^ mBar * x ^ (N - mBar + 1) := by
      intro c hc
      have hne : c ≠ c0 := (Finset.mem_erase.mp hc).1
      obtain ⟨hlen1, hlen_le⟩ := hne_len c hne
      rw [abs_mul, Finset.abs_prod]
      have hF_bnd : |iteratedDerivWithin c.length F (Icc 0 (X xmax)) (X x)| ≤
          (Kprev_max * (2 : ℝ) ^ (N - mBar + 1)) * x ^ (N - mBar + 1) := by
        have h1 := hFp_un.2.2 c.length hlen1 hlen_le (X x) (hmapsX hx)
        have hK_eq : K c.length = K_prev c.length := by
          dsimp only [K]; simp [show c.length ≠ mBar by omega]
        rw [hK_eq] at h1
        have hKp : K_prev c.length ≤ Kprev_max := hKprev_le c.length (by omega)
        have hpowX : (X x) ^ (N - c.length) ≤ (X x) ^ (N - mBar + 1) :=
          pow_le_pow_of_le_one hX_ge0 hX_le1 (by omega)
        have hpow2x : (X x) ^ (N - mBar + 1) ≤ (2 : ℝ) ^ (N - mBar + 1) * x ^ (N - mBar + 1) := by
          calc (X x) ^ (N - mBar + 1) ≤ (2 * x) ^ (N - mBar + 1) :=
                pow_le_pow_left₀ hX_ge0 hX_le2x _
            _ = (2 : ℝ) ^ (N - mBar + 1) * x ^ (N - mBar + 1) := mul_pow 2 x _
        calc |iteratedDerivWithin c.length F (Icc 0 (X xmax)) (X x)|
            ≤ K_prev c.length * (X x) ^ (N - c.length) := h1
          _ ≤ Kprev_max * ((2 : ℝ) ^ (N - mBar + 1) * x ^ (N - mBar + 1)) :=
              mul_le_mul hKp (hpowX.trans hpow2x) (pow_nonneg hX_ge0 _) (by linarith)
          _ = (Kprev_max * (2 : ℝ) ^ (N - mBar + 1)) * x ^ (N - mBar + 1) := by ring
      have hprod_bnd : (∏ j : Fin c.length,
          |iteratedDerivWithin (c.partSize j) X (Icc 0 xmax) x|) ≤ CX ^ mBar := by
        have h1 : (∏ j : Fin c.length, |iteratedDerivWithin (c.partSize j) X (Icc 0 xmax) x|) ≤
            ∏ _j : Fin c.length, CX :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            (fun j _ ↦ hX_der_bnd (c.partSize j) (c.partSize_pos j) (c.partSize_le j))
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        exact h1.trans (pow_le_pow_right₀ hCX1 c.length_le)
      calc |iteratedDerivWithin c.length F (Icc 0 (X xmax)) (X x)| *
            ∏ j : Fin c.length, |iteratedDerivWithin (c.partSize j) X (Icc 0 xmax) x|
          ≤ ((Kprev_max * (2 : ℝ) ^ (N - mBar + 1)) * x ^ (N - mBar + 1)) * CX ^ mBar :=
            mul_le_mul hF_bnd hprod_bnd (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        _ = (Kprev_max * (2 : ℝ) ^ (N - mBar + 1)) * CX ^ mBar * x ^ (N - mBar + 1) := by ring
    calc |∑ c ∈ Finset.univ.erase c0,
            iteratedDerivWithin c.length F (Icc 0 (X xmax)) (X x) *
              ∏ j : Fin c.length, iteratedDerivWithin (c.partSize j) X (Icc 0 xmax) x|
        ≤ ∑ c ∈ Finset.univ.erase c0,
            |iteratedDerivWithin c.length F (Icc 0 (X xmax)) (X x) *
              ∏ j : Fin c.length, iteratedDerivWithin (c.partSize j) X (Icc 0 xmax) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ Finset.univ.erase c0,
            (Kprev_max * (2 : ℝ) ^ (N - mBar + 1)) * CX ^ mBar * x ^ (N - mBar + 1) :=
          Finset.sum_le_sum hterm_bnd
      _ ≤ (Fintype.card (OrderedFinpartition mBar) : ℝ) *
            ((Kprev_max * (2 : ℝ) ^ (N - mBar + 1)) * CX ^ mBar * x ^ (N - mBar + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase c0).card : ℝ) ≤
              (Fintype.card (OrderedFinpartition mBar) : ℝ) := by
            exact_mod_cast (Finset.card_erase_le : (Finset.univ.erase c0).card ≤
              (Finset.univ : Finset (OrderedFinpartition mBar)).card)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_err2 * x ^ (N - mBar + 1) := by dsimp only [C_err2]; ring
  -- Step 4: Combine Smiley1 and Smiley2.
  have hf_m1 : |iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x| ≤
      Kprev_max * x ^ (N - mBar + 1) := by
    have h1 := hf_un.2.2 (mBar - 1) (by omega) (by omega) x hx
    have hK_eq : K (mBar - 1) = K_prev (mBar - 1) := by
      dsimp only [K]; simp [show mBar - 1 ≠ mBar by omega]
    have hpow_eq : N - (mBar - 1) = N - mBar + 1 := by omega
    rw [hK_eq, hpow_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hKprev_le (mBar - 1) (by omega)) (pow_nonneg hx0 _))
  have hf_m : |iteratedDerivWithin mBar f (Icc 0 xmax) x| ≤ Km * x ^ (N - mBar) := by
    have h1 := hf_un.2.2 mBar (by omega) le_rfl x hx
    have hK_eq : K mBar = Km := by dsimp only [K]; simp
    rwa [hK_eq] at h1
  have h1lam_nn : 0 ≤ 1 - lam * x := by
    have : lam * x ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hx_le hlam.le).trans hδ₄_lam
    linarith
  have hprod_le : |iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x)| *
      (derivWithin X (Icc 0 xmax) x) ^ mBar ≤ Km * x ^ (N - mBar) := by
    have hdX_pos : 0 < derivWithin X (Icc 0 xmax) x := by linarith [(hX_bnds x hx).1]
    have hlhs : |iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
          (derivWithin X (Icc 0 xmax) x) ^ mBar| =
        |iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x)| *
          (derivWithin X (Icc 0 xmax) x) ^ mBar := by
      rw [abs_mul, abs_of_pos (pow_pos hdX_pos mBar)]
    rw [← hlhs]
    have hid : iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
          (derivWithin X (Icc 0 xmax) x) ^ mBar =
        (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x)) +
        (lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x) +
        (iteratedDerivWithin mBar Y (Icc 0 xmax) x -
          (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
            lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x)) -
        (iteratedDerivWithin mBar Y (Icc 0 xmax) x -
          iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
            (derivWithin X (Icc 0 xmax) x) ^ mBar) := by ring
    rw [hid]
    have htri : |(-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x)) +
          (lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x) +
          (iteratedDerivWithin mBar Y (Icc 0 xmax) x -
            (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
              lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x)) -
          (iteratedDerivWithin mBar Y (Icc 0 xmax) x -
            iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
              (derivWithin X (Icc 0 xmax) x) ^ mBar)| ≤
        |iteratedDerivWithin mBar f (Icc 0 xmax) x| * (1 - lam * x) +
        lam * (mBar : ℝ) * |iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x| +
        |iteratedDerivWithin mBar Y (Icc 0 xmax) x -
          (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
            lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x)| +
        |iteratedDerivWithin mBar Y (Icc 0 xmax) x -
          iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
            (derivWithin X (Icc 0 xmax) x) ^ mBar| := by
      have hstep : |(-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x)) +
            (lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x) +
            (iteratedDerivWithin mBar Y (Icc 0 xmax) x -
              (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
                lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x)) -
            (iteratedDerivWithin mBar Y (Icc 0 xmax) x -
              iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
                (derivWithin X (Icc 0 xmax) x) ^ mBar)| ≤
          |-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x)| +
          |lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x| +
          |iteratedDerivWithin mBar Y (Icc 0 xmax) x -
            (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
              lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x)| +
          |iteratedDerivWithin mBar Y (Icc 0 xmax) x -
            iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
              (derivWithin X (Icc 0 xmax) x) ^ mBar| :=
        (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      have hmBar_nn : (0 : ℝ) ≤ (mBar : ℝ) := Nat.cast_nonneg mBar
      simpa only [abs_mul, abs_neg, abs_of_nonneg h1lam_nn, abs_of_pos hlam,
        abs_of_nonneg hmBar_nn] using hstep
    have hC4_le : C₄ ≤ Km * lam := by
      have h1 : C₄ / lam ≤ Km := (le_max_right _ _).trans hKm
      exact (div_le_iff₀ hlam).mp h1
    have hpow_succ : x ^ (N - mBar + 1) = x ^ (N - mBar) * x := pow_succ x (N - mBar)
    calc |(-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x)) +
            (lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x) +
            (iteratedDerivWithin mBar Y (Icc 0 xmax) x -
              (-iteratedDerivWithin mBar f (Icc 0 xmax) x * (1 - lam * x) +
                lam * (mBar : ℝ) * iteratedDerivWithin (mBar - 1) f (Icc 0 xmax) x)) -
            (iteratedDerivWithin mBar Y (Icc 0 xmax) x -
              iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x) *
                (derivWithin X (Icc 0 xmax) x) ^ mBar)|
        ≤ Km * x ^ (N - mBar) * (1 - lam * x) +
          lam * (mBar : ℝ) * (Kprev_max * x ^ (N - mBar + 1)) +
          x ^ (N - mBar + 1) + C_err2 * x ^ (N - mBar + 1) := by
          refine htri.trans (add_le_add (add_le_add (add_le_add ?_ ?_) hSmiley1) hSmiley2)
          · exact mul_le_mul_of_nonneg_right hf_m h1lam_nn
          · exact mul_le_mul_of_nonneg_left hf_m1 (by positivity)
      _ = Km * x ^ (N - mBar) - (Km * lam - C₄) * x ^ (N - mBar + 1) := by
          rw [hpow_succ]; dsimp only [C₄]; ring
      _ ≤ Km * x ^ (N - mBar) := by
          have hnn : 0 ≤ (Km * lam - C₄) * x ^ (N - mBar + 1) :=
            mul_nonneg (by linarith) (pow_nonneg hx0 _)
          linarith
  have hpow_dX : 1 ≤ (derivWithin X (Icc 0 xmax) x) ^ mBar := one_le_pow₀ (hX_bnds x hx).1
  have hK_eq : K mBar = Km := by dsimp only [K]; simp
  change |iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x)| ≤ K mBar * (X x) ^ (N - mBar)
  rw [hK_eq]
  calc |iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x)|
      ≤ |iteratedDerivWithin mBar F (Icc 0 (X xmax)) (X x)| *
          (derivWithin X (Icc 0 xmax) x) ^ mBar :=
        le_mul_of_one_le_right (abs_nonneg _) hpow_dX
    _ ≤ Km * x ^ (N - mBar) := hprod_le
    _ ≤ Km * (X x) ^ (N - mBar) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (hX_bnds x hx).2.1 (N - mBar))
          (by linarith)

/-- **Assertion 5** (Section 2.2, ``): For `Φ` in normal form of order `N + 100`
(`N ≥ 100`) on `U` with `lam > 0`, there exist constants `K : ℕ → ℝ` (with `K 0 = 1` and `K m ≥ 1`),
`C ≥ 1`, and `δ > 0` such that whenever `f` satisfies `SatisfiesCurveBounds N (N - 10) K xmax f`
with `0 < xmax ≤ δ`, the image `Φ '' graphOn f xmax` is `graphOn F Xmax` for a smooth function `F`
on `[0, Xmax]` satisfying `SatisfiesCurveBounds N (N - 10) K Xmax F`, with
`|Xmax - (xmax + xmax ^ 2)| ≤ C * xmax ^ 3` and `Xmax = (Φ (xmax, f xmax)).1`. -/
theorem assertion5 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsNormalForm Φ U lam (N + 100)) :
    ∃ (K : ℕ → ℝ) (C δ : ℝ),
      K 0 = 1 ∧ (∀ m, 1 ≤ m → m ≤ N - 10 → 1 ≤ K m) ∧ 1 ≤ C ∧ 0 < δ ∧
      Metric.closedBall ((0 : ℝ), (0 : ℝ)) (20 * δ) ⊆ U ∧
      ∀ {xmax : ℝ} {f : ℝ → ℝ}, 0 < xmax → xmax ≤ δ →
        SatisfiesCurveBounds N (N - 10) K xmax f →
        let Xmax := (Φ (xmax, f xmax)).1
        0 < Xmax ∧
        |Xmax - (xmax + xmax ^ 2)| ≤ C * xmax ^ 3 ∧
        ∃ F : ℝ → ℝ,
          Φ '' graphOn f xmax = graphOn F Xmax ∧
          SatisfiesCurveBounds N (N - 10) K Xmax F := by
  suffices hInd : ∀ M : ℕ, 1 ≤ M → M ≤ N - 10 →
      ∃ (K : ℕ → ℝ) (C δ : ℝ),
        K 0 = 1 ∧ (∀ m, 1 ≤ m → m ≤ M → 1 ≤ K m) ∧ 1 ≤ C ∧ 0 < δ ∧
        Metric.closedBall ((0 : ℝ), (0 : ℝ)) (20 * δ) ⊆ U ∧
        ∀ {xmax : ℝ} {f : ℝ → ℝ}, 0 < xmax → xmax ≤ δ →
          SatisfiesCurveBounds N M K xmax f →
          let X := fun t ↦ (Φ (t, f t)).1
          let Y := fun t ↦ (Φ (t, f t)).2
          0 < X xmax ∧
          |X xmax - (xmax + xmax ^ 2)| ≤ C * xmax ^ 3 ∧
          ∃ (G F : ℝ → ℝ),
            ContDiffOn ℝ ∞ G (Icc 0 (X xmax)) ∧
            MapsTo G (Icc 0 (X xmax)) (Icc 0 xmax) ∧
            (∀ x ∈ Icc 0 xmax, G (X x) = x) ∧
            (∀ u ∈ Icc 0 (X xmax), X (G u) = u) ∧
            (∀ x ∈ Icc 0 xmax, F (X x) = Y x) ∧
            Φ '' graphOn f xmax = graphOn F (X xmax) ∧
            SatisfiesCurveBounds N M K (X xmax) F ∧
            (∀ x ∈ Icc 0 xmax, 1 ≤ derivWithin X (Icc 0 xmax) x ∧ x ≤ X x ∧ X x ≤ 2 * x) by
    obtain ⟨K, C, δ, hK0, hK1, hC1, hδ, hball, hstep⟩ := hInd (N - 10) (by omega) le_rfl
    refine ⟨K, C, δ, hK0, hK1, hC1, hδ, hball, fun hxmax_pos hxmax_le hf ↦ ?_⟩
    obtain ⟨hXmax_pos, hX_err, _, F, _, _, _, _, _, hΦ_gr, hF_bnd, _⟩ := hstep hxmax_pos hxmax_le hf
    exact ⟨hXmax_pos, hX_err, F, hΦ_gr, hF_bnd⟩
  intro M hM1 hMN
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hM1 with hm0 | hm1
    · have hm_eq : m = 0 := by omega
      subst hm_eq
      obtain ⟨K₁_min, C_x, hK1min, hCx, hA3⟩ := assertion3 hN hΦ
      obtain ⟨δ₃, hδ₃, hball₃, hstep₃⟩ := hA3 K₁_min le_rfl
      let K : ℕ → ℝ := fun j ↦ if j = 0 then 1 else K₁_min
      refine ⟨K, C_x, δ₃, by simp [K], fun j hj1 _ ↦ by
        simp only [K, show j ≠ 0 by omega, ↓reduceIte]; exact hK1min,
        hCx, hδ₃, hball₃, ?_⟩
      intro xmax f hxmax_pos hxmax_le hf
      rw [satisfiesCurveBounds_def] at hf
      have hf' : SatisfiesCurveBounds N 1 (fun _ ↦ K₁_min) xmax f :=
        (satisfiesCurveBounds_def N 1 (fun _ ↦ K₁_min) xmax f).mpr
          ⟨hf.1, hf.2.1, fun j hj1 hjle x hx ↦ by
            have h1 := hf.2.2 j hj1 hjle x hx
            simpa only [K, show j ≠ 0 by omega, ↓reduceIte] using h1⟩
      obtain ⟨hXmax, hXerr, G, F, hG_cd, hG_maps, hGX, hXG, hFX, hgr, hFbnd, hXbnd⟩ :=
        hstep₃ hxmax_pos hxmax_le hf'
      rw [satisfiesCurveBounds_def] at hFbnd
      refine ⟨hXmax, hXerr, G, F, hG_cd, hG_maps, hGX, hXG, hFX, hgr,
        (satisfiesCurveBounds_def N (0 + 1) K _ F).mpr ⟨hFbnd.1, hFbnd.2.1, fun j hj1 hjle u hu ↦ by
          have h1 := hFbnd.2.2 j hj1 hjle u hu
          simpa only [K, show j ≠ 0 by omega, ↓reduceIte] using h1⟩, hXbnd⟩
    · have hm_pos : 1 ≤ m := by omega
      obtain ⟨K_prev, C_prev, δ_prev, hKp0, hKp1, hCp1, hδp, hball_p, hstep_p⟩ :=
        ih hm_pos (by omega)
      obtain ⟨K_min, hKmin1, hA4⟩ := assertion4 hN (by omega : 2 ≤ m + 1) hMN hΦ K_prev
        (fun j hj1 hjm ↦ hKp1 j hj1 (by omega))
      obtain ⟨δ₄, hδ₄, hball₄, hstep₄⟩ := hA4 K_min le_rfl
      let K : ℕ → ℝ := fun j ↦ if j = m + 1 then K_min else K_prev j
      let δ : ℝ := min δ_prev δ₄
      have hδ_pos : 0 < δ := lt_min hδp hδ₄
      refine ⟨K, C_prev, δ, by simp [K, hKp0], fun j hj1 hjm ↦ ?_, hCp1, hδ_pos,
        (Metric.closedBall_subset_closedBall (by linarith [min_le_left δ_prev δ₄])).trans hball_p,
        ?_⟩
      · dsimp only [K]
        split_ifs with h
        · exact hKmin1
        · exact hKp1 j hj1 (by omega)
      · intro xmax f hxmax_pos hxmax_le hf
        have hf_un := (satisfiesCurveBounds_def N (m + 1) K xmax f).mp hf
        have hxmax_p : xmax ≤ δ_prev := hxmax_le.trans (min_le_left _ _)
        have hxmax_4 : xmax ≤ δ₄ := hxmax_le.trans (min_le_right _ _)
        have hf_prev : SatisfiesCurveBounds N m K_prev xmax f :=
          (satisfiesCurveBounds_def N m K_prev xmax f).mpr
            ⟨hf_un.1, hf_un.2.1, fun j hj1 hjm x hx ↦ by
              have h1 := hf_un.2.2 j hj1 (by omega) x hx
              simpa only [K, show j ≠ m + 1 by omega, ↓reduceIte] using h1⟩
        obtain ⟨hXmax, hXerr, G, F, hG_cd, hG_maps, hGX, hXG, hFX, hgr, hFbnd_p, hXbnd⟩ :=
          hstep_p hxmax_pos hxmax_p hf_prev
        have hFp_un := (satisfiesCurveBounds_def N m K_prev _ F).mp hFbnd_p
        have hF_prevK : SatisfiesCurveBounds N (m + 1 - 1) K ((Φ (xmax, f xmax)).1) F := by
          rw [Nat.add_sub_cancel]
          exact (satisfiesCurveBounds_def N m K _ F).mpr
            ⟨hFp_un.1, hFp_un.2.1, fun j hj1 hjm u hu ↦ by
              have h1 := hFp_un.2.2 j hj1 hjm u hu
              simpa only [K, show j ≠ m + 1 by omega, ↓reduceIte] using h1⟩
        have hmapsX : MapsTo (fun t ↦ (Φ (t, f t)).1) (Icc 0 xmax)
            (Icc 0 ((Φ (xmax, f xmax)).1)) := fun t ht ↦ by
          have hmem : Φ (t, f t) ∈ graphOn F ((Φ (xmax, f xmax)).1) := by
            rw [← hgr]
            exact ⟨(t, f t), mem_graphOn_iff.mpr ⟨ht, rfl⟩, rfl⟩
          exact (mem_graphOn_iff.mp hmem).1
        have hFm1 := hstep₄ hxmax_pos hxmax_4 hf hXmax hmapsX hXbnd hFX hF_prevK
        refine ⟨hXmax, hXerr, G, F, hG_cd, hG_maps, hGX, hXG, hFX, hgr,
          (satisfiesCurveBounds_def N (m + 1) K _ F).mpr
            ⟨hFp_un.1, hFp_un.2.1, fun j hj1 hjm u hu ↦ ?_⟩, hXbnd⟩
        rcases eq_or_lt_of_le hjm with rfl | hlt
        · have hGu : G u ∈ Icc 0 xmax := hG_maps hu
          have hXu : (Φ (G u, f (G u))).1 = u := hXG u hu
          have hbound := hFm1 (G u) hGu
          dsimp only at hbound
          rwa [hXu] at hbound
        · have h1 := hFp_un.2.2 j hj1 (by omega) u hu
          simpa only [K, show j ≠ m + 1 by omega, ↓reduceIte] using h1

end Papers.arxiv_2108_04887

end
