module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Welch bounds
   with Applications", arXiv:2109.09296, https://arxiv.org/abs/2109.09296, DOI:
   https://doi.org/10.4134/CKMS.c220200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09296.PackingBounds

/-!
# Levenstein Bound (`arXiv:2109.09296v1`)

Formalization of Theorem 2.19(iii) (`\label{LEVENSTEINBOUND}`, Levenstein bound) via second-order
traceless Hermitian Welch bounds and degree-4 zonal spherical harmonic positivity.

## Source correspondence

From `CONTINUOUS.tex` (`arXiv:2109.09296v1`):

* Theorem 2.19(iii) (`\label{LEVENSTEINBOUND}`, `CONTINUOUS.tex:544-547`):
  `levenstein_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Finset InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_09296

section Levenstein

private def kroneckerDelta (d : ℕ) (r s : Fin d) : ℝ :=
  if r = s then 1 else 0

private lemma kroneckerDelta_sum (d : ℕ) (r : Fin d) :
    ∑ s : Fin d, kroneckerDelta d r s = 1 := by
  simp [kroneckerDelta]

private lemma kroneckerDelta_mul (d : ℕ) (r : Fin d) (f : Fin d → ℝ) :
    ∑ s : Fin d, kroneckerDelta d r s * f s = f r := by
  simp [kroneckerDelta]

private lemma kroneckerDelta_symm (d : ℕ) (r s : Fin d) :
    kroneckerDelta d r s = kroneckerDelta d s r := by
  dsimp only [kroneckerDelta]; split_ifs with h1 h2 h2 <;> simp_all

private lemma kroneckerDelta_const (d : ℕ) :
    ∑ a : Fin d, ∑ b : Fin d, kroneckerDelta d a b = (d : ℝ) := by
  simp_rw [kroneckerDelta_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private lemma kroneckerDelta_sq (d : ℕ) :
    ∑ a : Fin d, ∑ b : Fin d, kroneckerDelta d a b * kroneckerDelta d a b = (d : ℝ) := by
  have h : ∀ a b : Fin d,
      kroneckerDelta d a b * kroneckerDelta d a b = kroneckerDelta d a b := fun a b ↦ by
    dsimp only [kroneckerDelta]; split_ifs <;> simp
  simp_rw [h, kroneckerDelta_const]

private lemma kronecker_sum_swap_bc (d : ℕ) (f : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f a b c e =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f a c b e :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma kronecker_sum_swap_ce (d : ℕ) (f : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f a b c e =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f a b e c :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma kronecker_gram_symm_sum (d : ℕ) :
    let δ : Fin d → Fin d → ℝ := fun r s ↦ if r = s then 1 else 0
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) *
      (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
    3 * (d : ℝ) * ((d : ℝ) + 2) := by
  intro δ
  change ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (kroneckerDelta d a b * kroneckerDelta d c e +
        kroneckerDelta d a c * kroneckerDelta d b e +
        kroneckerDelta d a e * kroneckerDelta d b c) *
      (kroneckerDelta d a b * kroneckerDelta d c e +
        kroneckerDelta d a c * kroneckerDelta d b e +
        kroneckerDelta d a e * kroneckerDelta d b c) = 3 * (d : ℝ) * ((d : ℝ) + 2)
  set δ := kroneckerDelta d
  have hδ_mul : ∀ r (f : Fin d → ℝ), ∑ s, δ r s * f s = f r := kroneckerDelta_mul d
  have hδ_symm : ∀ r s : Fin d, δ r s = δ s r := kroneckerDelta_symm d
  have hδ_sq : ∑ a : Fin d, ∑ b : Fin d, δ a b * δ a b = (d : ℝ) := kroneckerDelta_sq d
  have h_same :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * δ c e) * (δ a b * δ c e) = (d : ℝ) ^ 2 := by
    have h1 : ∀ a b c e : Fin d,
        (δ a b * δ c e) * (δ a b * δ c e) = (δ a b * δ a b) * (δ c e * δ c e) := fun _ _ _ _ ↦ by
      ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hδ_sq]
    ring
  have h_diff :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * δ c e) * (δ a c * δ b e) = (d : ℝ) := by
    have h1 : ∀ a b c e : Fin d,
        (δ a b * δ c e) * (δ a c * δ b e) =
          δ a b * (δ a c * (δ c e * δ b e)) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, hδ_mul]
    have hdiag : ∀ a : Fin d, δ a a = 1 := fun a ↦ by simp [δ, kroneckerDelta]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h_swap_bc := kronecker_sum_swap_bc d
  have h_swap_ce := kronecker_sum_swap_ce d
  have h_diff_13 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * δ c e) * (δ a e * δ b c) = (d : ℝ) := by
    rw [h_swap_ce]
    refine Eq.trans ?_ h_diff
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm e c]
  have h_same_22 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a c * δ b e) * (δ a c * δ b e) = (d : ℝ) ^ 2 := by
    rw [h_swap_bc]; exact h_same
  have h_diff_23 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a c * δ b e) * (δ a e * δ b c) = (d : ℝ) := by
    rw [h_swap_bc, h_swap_ce]
    refine Eq.trans ?_ h_diff
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm e c, hδ_symm e b]
  have h_same_33 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a e * δ b c) * (δ a e * δ b c) = (d : ℝ) ^ 2 := by
    rw [h_swap_ce, h_swap_bc]; exact h_same
  have h9 : ∀ a b c e : Fin d,
      (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) *
        (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      (δ a b * δ c e) * (δ a b * δ c e) +
      2 * ((δ a b * δ c e) * (δ a c * δ b e)) +
      2 * ((δ a b * δ c e) * (δ a e * δ b c)) +
      (δ a c * δ b e) * (δ a c * δ b e) +
      2 * ((δ a c * δ b e) * (δ a e * δ b c)) +
      (δ a e * δ b c) * (δ a e * δ b c) := fun _ _ _ _ ↦ by ring
  simp only [h9, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [h_same, h_diff, h_diff_13, h_same_22, h_diff_23, h_same_33]
  ring

private lemma kronecker_mid_mid_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    (hx : ∑ r : Fin d, x r ^ 2 = 1) (hy : ∑ r : Fin d, y r ^ 2 = 1) :
    let δ : Fin d → Fin d → ℝ := fun r s ↦ if r = s then 1 else 0
    let t : ℝ := ∑ r : Fin d, y r * x r
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
        δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) *
      (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
        δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
    6 * ((d : ℝ) + 4) * t ^ 2 + 6 := by
  intro δ t
  change ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (kroneckerDelta d a b * x c * x e + kroneckerDelta d a c * x b * x e +
        kroneckerDelta d a e * x b * x c + kroneckerDelta d b c * x a * x e +
        kroneckerDelta d b e * x a * x c + kroneckerDelta d c e * x a * x b) *
      (kroneckerDelta d a b * y c * y e + kroneckerDelta d a c * y b * y e +
        kroneckerDelta d a e * y b * y c + kroneckerDelta d b c * y a * y e +
        kroneckerDelta d b e * y a * y c + kroneckerDelta d c e * y a * y b) =
    6 * ((d : ℝ) + 4) * t ^ 2 + 6
  set δ := kroneckerDelta d
  have hδ_mul : ∀ r (f : Fin d → ℝ), ∑ s, δ r s * f s = f r := kroneckerDelta_mul d
  have hδ_symm : ∀ r s : Fin d, δ r s = δ s r := kroneckerDelta_symm d
  have hδ_sq : ∑ a : Fin d, ∑ b : Fin d, δ a b * δ a b = (d : ℝ) := kroneckerDelta_sq d
  have hδ_pair : ∀ (v w : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ∑ b : Fin d, δ a b * v a * w b = ∑ a : Fin d, v a * w a := by
    intro v w
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have : ∀ b : Fin d, δ a b * v a * w b = δ a b * (v a * w b) := fun _ ↦ by ring
    simp_rw [this, hδ_mul]
  have h_id :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e) * (δ a b * y c * y e) = (d : ℝ) * t ^ 2 := by
    have h1 : ∀ a b c e : Fin d,
        (δ a b * x c * x e) * (δ a b * y c * y e) =
          (δ a b * δ a b) * ((y c * x c) * (y e * x e)) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hδ_sq]
    dsimp only [t]; ring
  have h_disj :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e) * (δ c e * y a * y b) = 1 := by
    have h1 : ∀ a b c e : Fin d,
        (δ a b * x c * x e) * (δ c e * y a * y b) =
          (δ a b * y a * y b) * (δ c e * x c * x e) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hδ_pair]
    have hy' : ∑ a : Fin d, y a * y a = 1 := by simpa [sq] using hy
    have hx' : ∑ c : Fin d, x c * x c = 1 := by simpa [sq] using hx
    rw [hy', hx', mul_one]
  have h_adj :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e) * (δ a c * y b * y e) = t ^ 2 := by
    have h1 : ∀ a b c e : Fin d,
        (δ a b * x c * x e) * (δ a c * y b * y e) =
          δ a c * (x c * (δ a b * (y b * (y e * x e)))) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum]
    change ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, δ a c * (x c * (δ a b * (y b * t))) = t ^ 2
    simp_rw [hδ_mul]
    simp_rw [← Finset.mul_sum, hδ_mul]
    have hassoc : ∀ a : Fin d, x a * (y a * t) = (x a * y a) * t := fun _ ↦ (mul_assoc _ _ _).symm
    simp_rw [hassoc]
    rw [← Finset.sum_mul]
    have hdot' : ∑ r : Fin d, x r * y r = t :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hdot']
    ring
  have h_swap_bc := kronecker_sum_swap_bc d
  have h_swap_ce := kronecker_sum_swap_ce d
  have h_swap_ab : ∀ f : Fin d → Fin d → Fin d → Fin d → ℝ,
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f a b c e =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f b a c e := fun f ↦
    Finset.sum_comm
  have h_row1 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
      (d : ℝ) * t ^ 2 + 4 * t ^ 2 + 1 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have t3 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e) * (δ a e * y b * y c) = t ^ 2 := by
      rw [h_swap_ce]
      refine Eq.trans ?_ h_adj
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    have t4 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e) * (δ b c * y a * y e) = t ^ 2 := by
      rw [h_swap_ab]
      refine Eq.trans ?_ h_adj
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hδ_symm b a]
    have t5 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e) * (δ b e * y a * y c) = t ^ 2 := by
      rw [h_swap_ab, h_swap_ce]
      refine Eq.trans ?_ h_adj
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hδ_symm b a]
      ring
    linarith
  have h_row2 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a c * x b * x e) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
      (d : ℝ) * t ^ 2 + 4 * t ^ 2 + 1 := by
    rw [h_swap_bc]
    refine Eq.trans ?_ h_row1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm c b]
    ring
  have h_row3 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a e * x b * x c) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
      (d : ℝ) * t ^ 2 + 4 * t ^ 2 + 1 := by
    rw [h_swap_ce]
    refine Eq.trans ?_ h_row2
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm e c]
    ring
  have h_row4 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ b c * x a * x e) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
      (d : ℝ) * t ^ 2 + 4 * t ^ 2 + 1 := by
    rw [h_swap_ab]
    refine Eq.trans ?_ h_row2
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm b a]
    ring
  have h_row5 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ b e * x a * x c) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
      (d : ℝ) * t ^ 2 + 4 * t ^ 2 + 1 := by
    rw [h_swap_ab]
    refine Eq.trans ?_ h_row3
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm b a]
    ring
  have h_row6 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ c e * x a * x b) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
      (d : ℝ) * t ^ 2 + 4 * t ^ 2 + 1 := by
    rw [h_swap_bc]
    refine Eq.trans ?_ h_row5
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm c b]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

private lemma kronecker_mid_right_sum {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (hv : ∑ r : Fin d, v r ^ 2 = 1) :
    let δ : Fin d → Fin d → ℝ := fun r s ↦ if r = s then 1 else 0
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (δ a b * v c * v e + δ a c * v b * v e + δ a e * v b * v c +
        δ b c * v a * v e + δ b e * v a * v c + δ c e * v a * v b) *
      (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
    6 * ((d : ℝ) + 2) := by
  intro δ
  change ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (kroneckerDelta d a b * v c * v e + kroneckerDelta d a c * v b * v e +
        kroneckerDelta d a e * v b * v c + kroneckerDelta d b c * v a * v e +
        kroneckerDelta d b e * v a * v c + kroneckerDelta d c e * v a * v b) *
      (kroneckerDelta d a b * kroneckerDelta d c e +
        kroneckerDelta d a c * kroneckerDelta d b e +
        kroneckerDelta d a e * kroneckerDelta d b c) = 6 * ((d : ℝ) + 2)
  set δ := kroneckerDelta d
  have hδ_mul : ∀ r (f : Fin d → ℝ), ∑ s, δ r s * f s = f r := kroneckerDelta_mul d
  have hδ_symm : ∀ r s : Fin d, δ r s = δ s r := kroneckerDelta_symm d
  have hδ_sq : ∑ a : Fin d, ∑ b : Fin d, δ a b * δ a b = (d : ℝ) := kroneckerDelta_sq d
  have hδ_pair : ∀ (w : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ∑ b : Fin d, δ a b * w a * w b = ∑ a : Fin d, w a * w a := by
    intro w
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have : ∀ b : Fin d, δ a b * w a * w b = δ a b * (w a * w b) := fun _ ↦ by ring
    simp_rw [this, hδ_mul]
  have hv' : ∑ a : Fin d, v a * v a = 1 := by simpa [sq] using hv
  have h_match :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * v c * v e) * (δ a b * δ c e) = (d : ℝ) := by
    have h1 : ∀ a b c e : Fin d,
        (δ a b * v c * v e) * (δ a b * δ c e) =
          (δ a b * δ a b) * (δ c e * v c * v e) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hδ_pair, hv', hδ_sq, mul_one]
  have h_cross :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * v c * v e) * (δ a c * δ b e) = 1 := by
    have h1 : ∀ a b c e : Fin d,
        (δ a b * v c * v e) * (δ a c * δ b e) =
          δ a c * (v c * (δ a b * (δ b e * v e))) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, hδ_mul]
    simp_rw [← Finset.mul_sum, hδ_mul]
    exact hv'
  have h_swap_bc := kronecker_sum_swap_bc d
  have h_swap_ce := kronecker_sum_swap_ce d
  have h_swap_ab : ∀ f : Fin d → Fin d → Fin d → Fin d → ℝ,
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f a b c e =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f b a c e := fun f ↦
    Finset.sum_comm
  have r1 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * v c * v e) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      (d : ℝ) + 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have c2 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * v c * v e) * (δ a e * δ b c) = 1 := by
      rw [h_swap_ce (f := fun a b c e : Fin d ↦ (δ a b * v c * v e) * (δ a e * δ b c))]
      refine Eq.trans ?_ h_cross
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    linarith
  have r2 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a c * v b * v e) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      (d : ℝ) + 2 := by
    rw [h_swap_bc]
    refine Eq.trans ?_ r1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm c b]
    ring
  have r3 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a e * v b * v c) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      (d : ℝ) + 2 := by
    rw [h_swap_ce]
    refine Eq.trans ?_ r2
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm e c]
    ring
  have r4 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ b c * v a * v e) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      (d : ℝ) + 2 := by
    rw [h_swap_ab]
    refine Eq.trans ?_ r2
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm b a]
    ring
  have r5 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ b e * v a * v c) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      (d : ℝ) + 2 := by
    rw [h_swap_ab]
    refine Eq.trans ?_ r3
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm b a]
    ring
  have r6 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ c e * v a * v b) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      (d : ℝ) + 2 := by
    rw [h_swap_bc]
    refine Eq.trans ?_ r5
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hδ_symm c b]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

/-- Feature map coordinates for the degree-4 zonal spherical harmonic kernel on `ℝ^d`. -/
private def gegenbauer4Feature {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (p : (Fin d × Fin d) × (Fin d × Fin d)) : ℝ :=
  let δ : Fin d → Fin d → ℝ := fun r s ↦ if r = s then 1 else 0
  let a := p.1.1; let b := p.1.2; let c := p.2.1; let e := p.2.2
  v a * v b * v c * v e -
    (1 / ((d : ℝ) + 4)) * (δ a b * v c * v e + δ a c * v b * v e + δ a e * v b * v c +
      δ b c * v a * v e + δ b e * v a * v c + δ c e * v a * v b) +
    (1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c)

/-- Algebraic expansion of the degree-4 Gegenbauer reproducing kernel on unit vectors in `ℝ^d`. -/
private lemma gegenbauer4_kernel_expand {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d))
    (hx : ∑ r : Fin d, x r ^ 2 = 1) (hy : ∑ r : Fin d, y r ^ 2 = 1) :
    let t : ℝ := ⟪y, x⟫_ℝ
    let A : ℝ := 1 / ((d : ℝ) + 4)
    let B : ℝ := 1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      gegenbauer4Feature x ((a, b), (c, e)) * gegenbauer4Feature y ((a, b), (c, e)) =
    t ^ 4 - 12 * A * t ^ 2 + 6 * B + A ^ 2 * (6 * ((d : ℝ) + 4) * t ^ 2 + 6) -
      2 * A * B * (6 * ((d : ℝ) + 2)) + B ^ 2 * (3 * (d : ℝ) * ((d : ℝ) + 2)) := by
  intro t A B
  let δ : Fin d → Fin d → ℝ := fun r s ↦ if r = s then 1 else 0
  have hδ_sum : ∀ r : Fin d, ∑ s : Fin d, δ r s = 1 := fun r ↦ by simp [δ]
  have hδ_mul : ∀ (r : Fin d) (f : Fin d → ℝ), ∑ s : Fin d, δ r s * f s = f r := fun r f ↦ by
    simp [δ]
  have hdot : ∑ r : Fin d, y r * x r = t := by
    dsimp only [t]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mul_comm]
  have h4 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (x a * x b * x c * x e) * (y a * y b * y c * y e) = t ^ 4 := by
    have h1 : ∀ a b c e : Fin d,
        (x a * x b * x c * x e) * (y a * y b * y c * y e) =
          (y a * x a) * ((y b * x b) * ((y c * x c) * (y e * x e))) := fun _ _ _ _ ↦ by
      ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hdot]
    ring
  have hδ_pair : ∀ (u v : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ∑ b : Fin d, δ a b * u a * v b = ∑ a : Fin d, u a * v a := by
    intro u v
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have : ∀ b : Fin d, δ a b * u a * v b = δ a b * (u a * v b) := fun _ ↦ by ring
    simp_rw [this, hδ_mul]
  have h_ab_1 : ∀ (u v : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (u a * u b * u c * u e) * (δ a b * v c * v e) =
      (∑ a : Fin d, u a * u a) * (∑ c : Fin d, u c * v c) ^ 2 := by
    intro u v
    have h1 : ∀ a b c e : Fin d,
        (u a * u b * u c * u e) * (δ a b * v c * v e) =
          (δ a b * u a * u b) * ((u c * v c) * (u e * v e)) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hδ_pair]
    ring
  have h_ac_1 : ∀ (u v : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (u a * u b * u c * u e) * (δ a c * v b * v e) =
      (∑ a : Fin d, u a * u a) * (∑ c : Fin d, u c * v c) ^ 2 := by
    intro u v
    have h1 : ∀ a b c e : Fin d,
        (u a * u b * u c * u e) * (δ a c * v b * v e) =
          (u b * v b) * (u a * (δ a c * (u c * (u e * v e)))) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, hδ_mul]
    have hcomm : ∀ x x_1 : Fin d,
        (u x_1 * v x_1) * (u x * (u x * ∑ i : Fin d, u i * v i)) =
          (u x * (u x * ∑ i : Fin d, u i * v i)) * (u x_1 * v x_1) := fun _ _ ↦ mul_comm _ _
    simp_rw [hcomm, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    ring
  have h_ae_1 : ∀ (u v : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (u a * u b * u c * u e) * (δ a e * v b * v c) =
      (∑ a : Fin d, u a * u a) * (∑ c : Fin d, u c * v c) ^ 2 := by
    intro u v
    have h1 : ∀ a b c e : Fin d,
        (u a * u b * u c * u e) * (δ a e * v b * v c) =
          (u b * v b) * ((u c * v c) * (u a * (δ a e * u e))) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, hδ_mul]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h_bc_1 : ∀ (u v : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (u a * u b * u c * u e) * (δ b c * v a * v e) =
      (∑ a : Fin d, u a * u a) * (∑ c : Fin d, u c * v c) ^ 2 := by
    intro u v
    have h1 : ∀ a b c e : Fin d,
        (u a * u b * u c * u e) * (δ b c * v a * v e) =
          (u a * v a) * (u b * (δ b c * (u c * (u e * v e)))) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, hδ_mul]
    rw [← Finset.sum_mul]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    ring
  have h_be_1 : ∀ (u v : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (u a * u b * u c * u e) * (δ b e * v a * v c) =
      (∑ a : Fin d, u a * u a) * (∑ c : Fin d, u c * v c) ^ 2 := by
    intro u v
    have h1 : ∀ a b c e : Fin d,
        (u a * u b * u c * u e) * (δ b e * v a * v c) =
          (u a * v a) * ((u c * v c) * (u b * (δ b e * u e))) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, hδ_mul]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h_ce_1 : ∀ (u v : EuclideanSpace ℝ (Fin d)),
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (u a * u b * u c * u e) * (δ c e * v a * v b) =
      (∑ a : Fin d, u a * u a) * (∑ c : Fin d, u c * v c) ^ 2 := by
    intro u v
    have h1 : ∀ a b c e : Fin d,
        (u a * u b * u c * u e) * (δ c e * v a * v b) =
          (u a * v a) * ((u b * v b) * (u c * (δ c e * u e))) := fun _ _ _ _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hδ_mul]
    ring
  have hcross1 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (x a * x b * x c * x e) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
        6 * t ^ 2 := by
    have hx' : ∑ a : Fin d, x a * x a = 1 := by simpa [sq] using hx
    have hdot' : ∑ c : Fin d, x c * y c = t := by
      rw [← hdot]; refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h_ab_1 x y, h_ac_1 x y, h_ae_1 x y, h_bc_1 x y, h_be_1 x y, h_ce_1 x y, hx', hdot']
    ring
  have hcross1' :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
          δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) *
          (y a * y b * y c * y e) = 6 * t ^ 2 := by
    have hy' : ∑ a : Fin d, y a * y a = 1 := by simpa [sq] using hy
    have hcomm : ∀ a b c e : Fin d,
        (δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
          δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) *
          (y a * y b * y c * y e) =
        (y a * y b * y c * y e) *
          (δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
            δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) := fun _ _ _ _ ↦ by
      ring
    simp_rw [hcomm, mul_add, Finset.sum_add_distrib]
    rw [h_ab_1 y x, h_ac_1 y x, h_ae_1 y x, h_bc_1 y x, h_be_1 y x, h_ce_1 y x, hy', hdot]
    ring
  have h_abce_2 : ∀ u : EuclideanSpace ℝ (Fin d),
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (u a * u b * u c * u e) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      3 * (∑ a : Fin d, u a * u a) ^ 2 := by
    intro u
    have h1 :
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          (u a * u b * u c * u e) * (δ a b * δ c e) = (∑ a : Fin d, u a * u a) ^ 2 := by
      have : ∀ a b c e : Fin d,
          (u a * u b * u c * u e) * (δ a b * δ c e) =
            (δ a b * u a * u b) * (δ c e * u c * u e) := fun _ _ _ _ ↦ by ring
      simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, hδ_pair]
      ring
    have h2 :
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          (u a * u b * u c * u e) * (δ a c * δ b e) = (∑ a : Fin d, u a * u a) ^ 2 := by
      have hcomm_bc : ∀ a : Fin d,
          ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            (u a * u b * u c * u e) * (δ a c * δ b e) =
          ∑ c : Fin d, ∑ b : Fin d, ∑ e : Fin d,
            (u a * u b * u c * u e) * (δ a c * δ b e) := fun _ ↦ Finset.sum_comm
      have hterm : ∀ a c b e : Fin d,
          (u a * u b * u c * u e) * (δ a c * δ b e) =
            (δ a c * u a * u c) * (δ b e * u b * u e) := fun _ _ _ _ ↦ by ring
      simp_rw [hcomm_bc, hterm, ← Finset.mul_sum, ← Finset.sum_mul, hδ_pair]
      ring
    have h3 :
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          (u a * u b * u c * u e) * (δ a e * δ b c) = (∑ a : Fin d, u a * u a) ^ 2 := by
      have hswap_ce :
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            (u a * u b * u c * u e) * (δ a e * δ b c) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            (u a * u b * u e * u c) * (δ a c * δ b e) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap_ce]
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2, h3]
    ring
  have hcross2 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (x a * x b * x c * x e) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) = 3 := by
    have hx' : ∑ a : Fin d, x a * x a = 1 := by simpa [sq] using hx
    rw [h_abce_2 x, hx']; ring
  have hcross2' :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) * (y a * y b * y c * y e) = 3 := by
    have hy' : ∑ a : Fin d, y a * y a = 1 := by simpa [sq] using hy
    have hcomm : ∀ a b c e : Fin d,
        (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) * (y a * y b * y c * y e) =
        (y a * y b * y c * y e) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) :=
      fun _ _ _ _ ↦ by ring
    simp_rw [hcomm, h_abce_2 y, hy']; ring
  have hmid_mid :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
          δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) *
        (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
          δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
      6 * ((d : ℝ) + 4) * t ^ 2 + 6 := by
    simpa only [hdot] using kronecker_mid_mid_sum x y hx hy
  have hmid_right :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
          δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) *
        (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      6 * ((d : ℝ) + 2) :=
    kronecker_mid_right_sum x hx
  have hright_mid :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) *
        (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
          δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
      6 * ((d : ℝ) + 2) := by
    have hcomm : ∀ a b c e : Fin d,
        (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) *
        (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
          δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) =
        (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
          δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) *
        (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) := fun _ _ _ _ ↦ by ring
    simp_rw [hcomm]
    exact kronecker_mid_right_sum y hy
  have hright_right :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) *
        (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
      3 * (d : ℝ) * ((d : ℝ) + 2) :=
    kronecker_gram_symm_sum d
  have hsplit_all :
      ∀ a b c e : Fin d,
        (x a * x b * x c * x e -
          A * (δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
            δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) +
          B * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c)) *
        (y a * y b * y c * y e -
          A * (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) +
          B * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c)) =
        (x a * x b * x c * x e) * (y a * y b * y c * y e) -
        A * ((x a * x b * x c * x e) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b)) +
        B * ((x a * x b * x c * x e) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c)) -
        A * ((δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
          δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) *
          (y a * y b * y c * y e)) +
        A ^ 2 * ((δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
          δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b)) -
        A * B * ((δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
          δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) *
          (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c)) +
        B * ((δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) * (y a * y b * y c * y e)) -
        A * B * ((δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) *
          (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
            δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b)) +
        B ^ 2 * ((δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) *
          (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c)) := fun _ _ _ _ ↦ by ring
  change ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (x a * x b * x c * x e -
        A * (δ a b * x c * x e + δ a c * x b * x e + δ a e * x b * x c +
          δ b c * x a * x e + δ b e * x a * x c + δ c e * x a * x b) +
        B * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c)) *
      (y a * y b * y c * y e -
        A * (δ a b * y c * y e + δ a c * y b * y e + δ a e * y b * y c +
          δ b c * y a * y e + δ b e * y a * y c + δ c e * y a * y b) +
        B * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c)) =
    t ^ 4 - 12 * A * t ^ 2 + 6 * B + A ^ 2 * (6 * ((d : ℝ) + 4) * t ^ 2 + 6) -
      2 * A * B * (6 * ((d : ℝ) + 2)) + B ^ 2 * (3 * (d : ℝ) * ((d : ℝ) + 2))
  simp only [hsplit_all]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum]
  rw [h4, hcross1, hcross2, hcross1', hmid_mid, hmid_right, hcross2', hright_mid, hright_right]
  ring

/-- Positive-definiteness of the degree-4 zonal spherical harmonic kernel
`G₄(t) = t ^ 4 - 6 / (d + 4) * t ^ 2 + 3 / ((d + 2) * (d + 4))` on unit vectors in `ℝ^d`. -/
private lemma real_gegenbauer4_gram_nonneg {n d : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1) :
    0 ≤ ∑ j : Fin n, ∑ l : Fin n,
      (⟪u j, u l⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u j, u l⟫_ℝ ^ 2 +
        3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) := by
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 → ∑ r : Fin d, w r ^ 2 = 1 := by
    intro w hw
    have h1 := EuclideanSpace.norm_eq w
    rw [hw, eq_comm,
      Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd4_ne : (d : ℝ) + 4 ≠ 0 := by positivity
  have hrat : ∀ t : ℝ,
      t ^ 4 - 12 * (1 / ((d : ℝ) + 4)) * t ^ 2 + 6 * (1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) +
        (1 / ((d : ℝ) + 4)) ^ 2 * (6 * ((d : ℝ) + 4) * t ^ 2 + 6) -
        2 * (1 / ((d : ℝ) + 4)) * (1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) * (6 * ((d : ℝ) + 2)) +
        (1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) ^ 2 * (3 * (d : ℝ) * ((d : ℝ) + 2)) =
      t ^ 4 - (6 / ((d : ℝ) + 4)) * t ^ 2 + 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)) := fun t ↦ by
    field_simp [hd2_ne, hd4_ne]
    ring
  have hkernel : ∀ j l : Fin n,
      ⟪u j, u l⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u j, u l⟫_ℝ ^ 2 +
        3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        gegenbauer4Feature (u l) ((a, b), (c, e)) * gegenbauer4Feature (u j) ((a, b), (c, e)) := by
    intro j l
    have huj := hnorm_sq (u j) (hu j)
    have hul := hnorm_sq (u l) (hu l)
    rw [gegenbauer4_kernel_expand (u l) (u j) hul huj]
    exact (hrat ⟪u j, u l⟫_ℝ).symm
  have hswap_l : ∀ F : Fin n → Fin d → Fin d → Fin d → Fin d → ℝ,
      ∑ l : Fin n, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, F l a b c e =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, ∑ l : Fin n, F l a b c e := by
    intro F
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n)) (t := Finset.univ (α := Fin d))]
  have hsum_eq :
      (∑ j : Fin n, ∑ l : Fin n,
        (⟪u j, u l⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u j, u l⟫_ℝ ^ 2 +
          3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)))) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (∑ j : Fin n, gegenbauer4Feature (u j) ((a, b), (c, e))) ^ 2 := by
    calc
      (∑ j : Fin n, ∑ l : Fin n,
          (⟪u j, u l⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u j, u l⟫_ℝ ^ 2 +
            3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))))
        = ∑ j : Fin n, ∑ l : Fin n, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            gegenbauer4Feature (u l) ((a, b), (c, e)) *
              gegenbauer4Feature (u j) ((a, b), (c, e)) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ hkernel j l
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            ∑ j : Fin n, ∑ l : Fin n,
              gegenbauer4Feature (u l) ((a, b), (c, e)) *
                gegenbauer4Feature (u j) ((a, b), (c, e)) := by
          simp_rw [hswap_l]
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            (∑ j : Fin n, gegenbauer4Feature (u j) ((a, b), (c, e))) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
  rw [hsum_eq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma lt_of_gerzonBound_lt (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ} (hd : 1 ≤ d)
    (hn : gerzonBound 𝕜 d < n) : d < n :=
  lt_of_le_of_lt (gerzonBound_ge_self 𝕜 hd) hn

private lemma two_le_of_gerzonBound_lt (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ} (hd : 1 ≤ d)
    (hn : gerzonBound 𝕜 d < n) : 2 ≤ n := by
  have := lt_of_gerzonBound_lt 𝕜 hd hn
  omega

/-- Small-`M` branch (`M ^ 2 < 2 / d`) of the Levenstein bound via second-order traceless
Hermitian Welch bound (`real_welch_gram_bound` on `tracelessRankOne`). -/
private lemma levenstein_bound_small_M {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd2 : 2 ≤ d)
    (hn : gerzonBound 𝕜 d < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1)
    (hM_small :
      ((offDiagFinPairs n).sup'
        (offDiagFinPairs_nonempty (two_le_of_gerzonBound_lt 𝕜 (by omega) hn))
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)) ^ 2 < 2 / (d : ℝ)) :
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    ((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
        (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1)) ≤
      ((offDiagFinPairs n).sup'
        (offDiagFinPairs_nonempty (two_le_of_gerzonBound_lt 𝕜 (by omega) hn))
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)) ^ 2 := by
  intro m
  have hd : 1 ≤ d := by omega
  have hdn : d < n := lt_of_gerzonBound_lt 𝕜 hd hn
  have hn2 : 2 ≤ n := two_le_of_gerzonBound_lt 𝕜 hd hn
  set M : ℝ := (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn2)
    (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd2
    linarith
  have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  have hm_pos : 0 < m := by
    dsimp only [m]
    have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
    positivity
  have hmd1_pos : 0 < m * (d : ℝ) + 1 := by positivity
  let X : Fin n → tracelessHermitianSubmodule 𝕜 d := fun j ↦ tracelessRankOne hd (τ j) (hnorm j)
  have hX_inner : ∀ j l : Fin n,
      ⟪X j, X l⟫_ℝ = ‖⟪τ j, τ l⟫_𝕜‖ ^ 2 - 1 / (d : ℝ) := fun j l ↦
    inner_tracelessRankOne hd (hnorm j) (hnorm l)
  have hX_norm_sq : ∀ j : Fin n, ‖X j‖ ^ 2 = 1 - 1 / (d : ℝ) := fun j ↦ by
    rw [← real_inner_self_eq_norm_sq, hX_inner j j,
      inner_self_eq_norm_sq_to_K, hnorm j]
    simp
  have hsum_all_nn : 0 ≤ ∑ j : Fin n, ∑ l : Fin n, ⟪X j, X l⟫_ℝ := by
    have h1 : ∑ j : Fin n, ∑ l : Fin n, ⟪X j, X l⟫_ℝ = ‖∑ j : Fin n, X j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (inner_sum Finset.univ (fun l ↦ X l) (X j)).symm
    rw [h1]
    exact sq_nonneg _
  have hcard_off : ((offDiagFinPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hsdiff : offDiagFinPairs n =
        (Finset.univ : Finset (Fin n × Fin n)) \
          Finset.univ.image (fun j : Fin n ↦ (j, j)) := by
      ext ⟨j, k⟩; simp [mem_offDiagFinPairs_iff, eq_comm]
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hcast : ((n * n - n : ℕ) : ℝ) = (n : ℝ) * (n : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
    rw [hcast]; ring
  have hsum_off_ge :
      -(n : ℝ) * (1 - 1 / (d : ℝ)) ≤
        ∑ p ∈ offDiagFinPairs n, ⟪X p.1, X p.2⟫_ℝ := by
    have hpart := sum_add_sum_offDiagFinPairs n (fun p ↦ ⟪X p.1, X p.2⟫_ℝ)
    have hdiag_sum :
        ∑ j : Fin n, ⟪X j, X j⟫_ℝ = (n : ℝ) * (1 - 1 / (d : ℝ)) := by
      simp only [real_inner_self_eq_norm_sq, hX_norm_sq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hquad_off :
      ∑ p ∈ offDiagFinPairs n, ⟪X p.1, X p.2⟫_ℝ ^ 2 ≤
        (M ^ 2 - 2 / (d : ℝ)) * ∑ p ∈ offDiagFinPairs n, ⟪X p.1, X p.2⟫_ℝ +
          (n : ℝ) * ((n : ℝ) - 1) * ((1 / (d : ℝ)) * (M ^ 2 - 1 / (d : ℝ))) := by
    calc ∑ p ∈ offDiagFinPairs n, ⟪X p.1, X p.2⟫_ℝ ^ 2
        ≤ ∑ p ∈ offDiagFinPairs n,
            ((M ^ 2 - 2 / (d : ℝ)) * ⟪X p.1, X p.2⟫_ℝ +
              (1 / (d : ℝ)) * (M ^ 2 - 1 / (d : ℝ))) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hleM : ‖⟪τ p.1, τ p.2⟫_𝕜‖ ≤ M :=
            Finset.le_sup' (f := fun q : Fin n × Fin n ↦ ‖⟪τ q.1, τ q.2⟫_𝕜‖) hp
          have hsq_le : ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hleM 2
          have hy_lo : 0 ≤ ⟪X p.1, X p.2⟫_ℝ + 1 / (d : ℝ) := by
            rw [hX_inner]; linarith [sq_nonneg ‖⟪τ p.1, τ p.2⟫_𝕜‖]
          have hy_hi : ⟪X p.1, X p.2⟫_ℝ - (M ^ 2 - 1 / (d : ℝ)) ≤ 0 := by
            rw [hX_inner]; linarith
          have hprod_le :
              (⟪X p.1, X p.2⟫_ℝ + 1 / (d : ℝ)) *
                (⟪X p.1, X p.2⟫_ℝ - (M ^ 2 - 1 / (d : ℝ))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hy_lo hy_hi
          linarith [show (⟪X p.1, X p.2⟫_ℝ + 1 / (d : ℝ)) *
              (⟪X p.1, X p.2⟫_ℝ - (M ^ 2 - 1 / (d : ℝ))) =
            ⟪X p.1, X p.2⟫_ℝ ^ 2 - ((M ^ 2 - 2 / (d : ℝ)) * ⟪X p.1, X p.2⟫_ℝ +
              (1 / (d : ℝ)) * (M ^ 2 - 1 / (d : ℝ))) by ring]
      _ = (M ^ 2 - 2 / (d : ℝ)) * ∑ p ∈ offDiagFinPairs n, ⟪X p.1, X p.2⟫_ℝ +
            (n : ℝ) * ((n : ℝ) - 1) * ((1 / (d : ℝ)) * (M ^ 2 - 1 / (d : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
            hcard_off]
  have hquad_ub :
      ∑ p ∈ offDiagFinPairs n, ⟪X p.1, X p.2⟫_ℝ ^ 2 ≤
        (M ^ 2 - 2 / (d : ℝ)) * (-(n : ℝ) * (1 - 1 / (d : ℝ))) +
          (n : ℝ) * ((n : ℝ) - 1) * ((1 / (d : ℝ)) * (M ^ 2 - 1 / (d : ℝ))) := by
    have hneg_coeff : M ^ 2 - 2 / (d : ℝ) ≤ 0 := by linarith
    nlinarith only [hquad_off, hsum_off_ge, hneg_coeff]
  have hwelch := real_welch_gram_bound X
  have hdim_le : (Module.finrank ℝ (tracelessHermitianSubmodule 𝕜 d) : ℝ) ≤
      ((gerzonBound 𝕜 d - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (finrank_tracelessHermitianSubmodule_le 𝕜 hd)
  have hD_cast := cast_gerzonBound_sub_one 𝕜 hd
  dsimp only at hD_cast
  have hD_pos : (0 : ℝ) < ((gerzonBound 𝕜 d - 1 : ℕ) : ℝ) := by
    rw [hD_cast]
    exact mul_pos hd1_pos hmd1_pos
  have hgram_split :
      ∑ j : Fin n, ∑ l : Fin n, ⟪X j, X l⟫_ℝ ^ 2 =
        (n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 + ∑ p ∈ offDiagFinPairs n, ⟪X p.1, X p.2⟫_ℝ ^ 2 := by
    have hpart := sum_add_sum_offDiagFinPairs n (fun p ↦ ⟪X p.1, X p.2⟫_ℝ ^ 2)
    have hdiag_sum :
        ∑ j : Fin n, ⟪X j, X j⟫_ℝ ^ 2 = (n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 := by
      simp only [real_inner_self_eq_norm_sq, hX_norm_sq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hnorm_total : ∑ j : Fin n, ‖X j‖ ^ 2 = (n : ℝ) * (1 - 1 / (d : ℝ)) := by
    simp only [hX_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hnorm_total, hgram_split] at hwelch
  have hsum_nn : 0 ≤ (n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 +
      ∑ p ∈ offDiagFinPairs n, ⟪X p.1, X p.2⟫_ℝ ^ 2 := by
    rw [← hgram_split]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hwelch' :
      ((n : ℝ) * (1 - 1 / (d : ℝ))) ^ 2 ≤
        ((gerzonBound 𝕜 d - 1 : ℕ) : ℝ) *
          ((n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 + ∑ p ∈ offDiagFinPairs n, ⟪X p.1, X p.2⟫_ℝ ^ 2) :=
    hwelch.trans (mul_le_mul_of_nonneg_right hdim_le hsum_nn)
  have hcomb :
      ((n : ℝ) * (1 - 1 / (d : ℝ))) ^ 2 ≤
        ((gerzonBound 𝕜 d - 1 : ℕ) : ℝ) *
          ((n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 +
            ((M ^ 2 - 2 / (d : ℝ)) * (-(n : ℝ) * (1 - 1 / (d : ℝ))) +
              (n : ℝ) * ((n : ℝ) - 1) * ((1 / (d : ℝ)) * (M ^ 2 - 1 / (d : ℝ))))) :=
    hwelch'.trans (mul_le_mul_of_nonneg_left (by linarith) hD_pos.le)
  rw [hD_cast] at hcomb
  rw [div_le_iff₀ (mul_pos hnd_pos hmd1_pos)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpoly :
      (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1)) * M ^ 2 -
        ((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) =
      ((d : ℝ) / ((n : ℝ) * ((d : ℝ) - 1))) *
        (((d : ℝ) - 1) * (m * (d : ℝ) + 1) *
          ((n : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 +
            ((M ^ 2 - 2 / (d : ℝ)) * (-(n : ℝ) * (1 - 1 / (d : ℝ))) +
              (n : ℝ) * ((n : ℝ) - 1) * ((1 / (d : ℝ)) * (M ^ 2 - 1 / (d : ℝ))))) -
          ((n : ℝ) * (1 - 1 / (d : ℝ))) ^ 2) := by
    field_simp [hd_pos.ne', hd1_pos.ne', hn_pos.ne']
    ring
  have hfactor_nn : 0 ≤ (d : ℝ) / ((n : ℝ) * ((d : ℝ) - 1)) := by positivity
  have hnn :
      0 ≤ (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1)) * M ^ 2 -
        ((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) :=
    hpoly ▸ mul_nonneg hfactor_nn (sub_nonneg.mpr hcomb)
  linarith

/-- Real degree-4 Gegenbauer branch (`Module.finrank ℝ 𝕜 = 1`, `d ≥ 5`, `2 / d ≤ M ^ 2`) of the
Levenstein bound (`real_gegenbauer4_gram_nonneg`). -/
private lemma levenstein_bound_real_deg4 {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd5 : 5 ≤ d)
    (hn : gerzonBound 𝕜 d < n) (hfr1 : Module.finrank ℝ 𝕜 = 1)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1)
    (_hM_large :
      2 / (d : ℝ) ≤
        ((offDiagFinPairs n).sup'
          (offDiagFinPairs_nonempty (two_le_of_gerzonBound_lt 𝕜 (by omega) hn))
          (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)) ^ 2) :
    ((n : ℝ) * ((1 : ℝ) / 2 + 1) - (d : ℝ) * ((1 : ℝ) / 2 * (d : ℝ) + 1)) /
        (((n : ℝ) - (d : ℝ)) * ((1 : ℝ) / 2 * (d : ℝ) + 1)) ≤
      ((offDiagFinPairs n).sup'
        (offDiagFinPairs_nonempty (two_le_of_gerzonBound_lt 𝕜 (by omega) hn))
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)) ^ 2 := by
  have hd : 1 ≤ d := by omega
  have hdn : d < n := lt_of_gerzonBound_lt 𝕜 hd hn
  have hn2 : 2 ≤ n := two_le_of_gerzonBound_lt 𝕜 hd hn
  set M : ℝ := (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn2)
    (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd5_cast : (5 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd5
  have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  have hlev_le :
      ((n : ℝ) * (1 / 2 + 1) - (d : ℝ) * (1 / 2 * (d : ℝ) + 1)) /
          (((n : ℝ) - (d : ℝ)) * (1 / 2 * (d : ℝ) + 1)) ≤ 3 / ((d : ℝ) + 2) := by
    rw [div_le_div_iff₀ (mul_pos hnd_pos (by positivity)) (by positivity)]
    have hprod : 0 < (d : ℝ) * ((d : ℝ) - 1) * (1 / 2 * (d : ℝ) + 1) :=
      mul_pos (mul_pos hd_pos (by linarith)) (by positivity)
    nlinarith only [hprod]
  by_cases hM6 : 6 / ((d : ℝ) + 4) ≤ M ^ 2
  · refine hlev_le.trans (le_trans ?_ hM6)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · push Not at hM6
    have hI : (RCLike.I : 𝕜) = 0 := by
      by_contra hI0
      have himI : RCLike.im (RCLike.I : 𝕜) ≠ 0 := by
        intro him0; apply hI0
        rw [← RCLike.re_add_im (RCLike.I : 𝕜), RCLike.I_re, him0]; simp
      have hli : LinearIndependent ℝ ![(1 : 𝕜), RCLike.I] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.real_smul_eq_coe_mul, mul_one] at hg
        have hre := congrArg RCLike.re hg
        have him := congrArg RCLike.im hg
        simp only [map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.I_re, mul_zero,
          RCLike.ofReal_im, zero_mul, sub_self, add_zero, map_zero, RCLike.mul_im,
          zero_add] at hre him
        have hg1 : g 1 = 0 := (mul_eq_zero.mp him).resolve_right himI
        intro i; fin_cases i <;> simp [hre, hg1]
      have hspan : Submodule.span ℝ (Set.range ![(1 : 𝕜), RCLike.I]) = ⊤ := by
        rw [eq_top_iff]; intro z _
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![RCLike.re z, RCLike.im z], ?_⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.real_smul_eq_coe_mul, mul_one]
        exact RCLike.re_add_im z
      have h2 : Module.finrank ℝ 𝕜 = 2 := by
        rw [← finrank_top ℝ 𝕜, ← hspan, finrank_span_eq_card hli]; simp
      omega
    let u : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦
      WithLp.toLp 2 fun r : Fin d ↦ RCLike.re (τ j r)
    have hu_norm : ∀ j : Fin n, ‖u j‖ = 1 := by
      intro j
      have h1 : ∀ r : Fin d, ‖τ j r‖ = |RCLike.re (τ j r)| := by
        intro r
        have hzr : τ j r = ((RCLike.re (τ j r) : ℝ) : 𝕜) := by
          conv_lhs => rw [← RCLike.re_add_im (τ j r), hI, mul_zero, add_zero]
        conv_lhs => rw [hzr, RCLike.norm_ofReal]
      rw [EuclideanSpace.norm_eq, ← hnorm j, EuclideanSpace.norm_eq]
      simp only [u, Real.norm_eq_abs, h1]
    have hu_inner_sq : ∀ j l : Fin n, ⟪u j, u l⟫_ℝ ^ 2 = ‖⟪τ j, τ l⟫_𝕜‖ ^ 2 := by
      intro j l
      have hdot_eq : ⟪τ j, τ l⟫_𝕜 = ((⟪u j, u l⟫_ℝ : ℝ) : 𝕜) := by
        rw [PiLp.inner_apply, PiLp.inner_apply, RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hzr : τ j r = ((RCLike.re (τ j r) : ℝ) : 𝕜) := by
          conv_lhs => rw [← RCLike.re_add_im (τ j r), hI, mul_zero, add_zero]
        have hzl : τ l r = ((RCLike.re (τ l r) : ℝ) : 𝕜) := by
          conv_lhs => rw [← RCLike.re_add_im (τ l r), hI, mul_zero, add_zero]
        rw [hzr, hzl]
        simp [u, RCLike.inner_apply, mul_comm]
      rw [hdot_eq, RCLike.norm_ofReal, sq_abs]
    have hgeg := real_gegenbauer4_gram_nonneg hu_norm
    have hcard_off : ((offDiagFinPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hsdiff : offDiagFinPairs n =
          (Finset.univ : Finset (Fin n × Fin n)) \
            Finset.univ.image (fun j : Fin n ↦ (j, j)) := by
        ext ⟨j, k⟩; simp [mem_offDiagFinPairs_iff, eq_comm]
      rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      simp only [Finset.card_univ, Fintype.card_fin]
      have hcast : ((n * n - n : ℕ) : ℝ) = (n : ℝ) * (n : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
      rw [hcast]; ring
    have hoff_ub :
        ∑ p ∈ offDiagFinPairs n,
            (⟪u p.1, u p.2⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u p.1, u p.2⟫_ℝ ^ 2 +
              3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) ≤
          (M ^ 2 - 6 / ((d : ℝ) + 4)) *
            ∑ p ∈ offDiagFinPairs n, ⟪u p.1, u p.2⟫_ℝ ^ 2 +
            (n : ℝ) * ((n : ℝ) - 1) * (3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) := by
      calc ∑ p ∈ offDiagFinPairs n,
              (⟪u p.1, u p.2⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u p.1, u p.2⟫_ℝ ^ 2 +
                3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)))
          ≤ ∑ p ∈ offDiagFinPairs n,
              ((M ^ 2 - 6 / ((d : ℝ) + 4)) * ⟪u p.1, u p.2⟫_ℝ ^ 2 +
                3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hleM : ‖⟪τ p.1, τ p.2⟫_𝕜‖ ≤ M :=
              Finset.le_sup' (f := fun q : Fin n × Fin n ↦ ‖⟪τ q.1, τ q.2⟫_𝕜‖) hp
            have hsq_le : ⟪u p.1, u p.2⟫_ℝ ^ 2 ≤ M ^ 2 := by
              rw [hu_inner_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hleM 2
            have hprod_le :
                ⟪u p.1, u p.2⟫_ℝ ^ 2 * (⟪u p.1, u p.2⟫_ℝ ^ 2 - M ^ 2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
            linarith [show ⟪u p.1, u p.2⟫_ℝ ^ 2 * (⟪u p.1, u p.2⟫_ℝ ^ 2 - M ^ 2) =
              (⟪u p.1, u p.2⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u p.1, u p.2⟫_ℝ ^ 2) -
                (M ^ 2 - 6 / ((d : ℝ) + 4)) * ⟪u p.1, u p.2⟫_ℝ ^ 2 by ring]
        _ = (M ^ 2 - 6 / ((d : ℝ) + 4)) *
              ∑ p ∈ offDiagFinPairs n, ⟪u p.1, u p.2⟫_ℝ ^ 2 +
              (n : ℝ) * ((n : ℝ) - 1) * (3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
              hcard_off]
    have hgeg_split :
        ∑ j : Fin n, ∑ l : Fin n,
            (⟪u j, u l⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u j, u l⟫_ℝ ^ 2 +
              3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) =
          (n : ℝ) * (1 - 6 / ((d : ℝ) + 4) +
            3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) +
          ∑ p ∈ offDiagFinPairs n,
            (⟪u p.1, u p.2⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u p.1, u p.2⟫_ℝ ^ 2 +
              3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) := by
      have hpart := sum_add_sum_offDiagFinPairs n
        (fun p ↦ ⟪u p.1, u p.2⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u p.1, u p.2⟫_ℝ ^ 2 +
          3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)))
      have hdiag_sum :
          ∑ j : Fin n,
            (⟪u j, u j⟫_ℝ ^ 4 - (6 / ((d : ℝ) + 4)) * ⟪u j, u j⟫_ℝ ^ 2 +
              3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) =
          (n : ℝ) * (1 - 6 / ((d : ℝ) + 4) +
            3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) := by
        have hself1 : ∀ j : Fin n, ⟪u j, u j⟫_ℝ = 1 := fun j ↦ by
          rw [real_inner_self_eq_norm_sq, hu_norm j, one_pow]
        simp only [hself1, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      linarith
    have hwelch_off :
        (n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ) ≤
          ∑ p ∈ offDiagFinPairs n, ⟪u p.1, u p.2⟫_ℝ ^ 2 := by
      have hw := real_welch_gram_bound u
      have hnorm_u : ∑ j : Fin n, ‖u j‖ ^ 2 = (n : ℝ) := by
        simp only [hu_norm, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by
        simp
      rw [hnorm_u, hfin] at hw
      have hsplit2 :
          ∑ j : Fin n, ∑ l : Fin n, ⟪u j, u l⟫_ℝ ^ 2 =
            (n : ℝ) + ∑ p ∈ offDiagFinPairs n, ⟪u p.1, u p.2⟫_ℝ ^ 2 := by
        have hpart := sum_add_sum_offDiagFinPairs n (fun p ↦ ⟪u p.1, u p.2⟫_ℝ ^ 2)
        have hdiag_sum : ∑ j : Fin n, ⟪u j, u j⟫_ℝ ^ 2 = (n : ℝ) := by
          have hself1 : ∀ j : Fin n, ⟪u j, u j⟫_ℝ = 1 := fun j ↦ by
            rw [real_inner_self_eq_norm_sq, hu_norm j, one_pow]
          simp only [hself1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
        linarith
      rw [hsplit2] at hw
      rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
      nlinarith only [hw, hd_pos]
    have hcomb_ub :
        0 ≤ (n : ℝ) * (1 - 6 / ((d : ℝ) + 4) + 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) +
          ((M ^ 2 - 6 / ((d : ℝ) + 4)) * ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) +
            (n : ℝ) * ((n : ℝ) - 1) * (3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)))) := by
      have hneg : M ^ 2 - 6 / ((d : ℝ) + 4) ≤ 0 := by linarith
      nlinarith only [hgeg, hgeg_split, hoff_ub, hwelch_off, hneg]
    have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    have hd4_pos : (0 : ℝ) < (d : ℝ) + 4 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_iff₀ (mul_pos hnd_pos (by positivity))]
    have hpoly :
        (((n : ℝ) - (d : ℝ)) * ((1 : ℝ) / 2 * (d : ℝ) + 1)) * M ^ 2 -
          ((n : ℝ) * ((1 : ℝ) / 2 + 1) - (d : ℝ) * ((1 : ℝ) / 2 * (d : ℝ) + 1)) =
        ((d : ℝ) * ((d : ℝ) + 2) / (2 * (n : ℝ))) *
          ((n : ℝ) * (1 - 6 / ((d : ℝ) + 4) + 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) +
            ((M ^ 2 - 6 / ((d : ℝ) + 4)) * ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) +
              (n : ℝ) * ((n : ℝ) - 1) * (3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))))) := by
      field_simp [hd_pos.ne', hd2_pos.ne', hd4_pos.ne', hn_pos.ne']
      ring
    have hfac_nn : 0 ≤ (d : ℝ) * ((d : ℝ) + 2) / (2 * (n : ℝ)) := by positivity
    nlinarith [hcomb_ub, hpoly, hfac_nn]

/-- **Levenstein bound** (Theorem 2.19(iii),
`CONTINUOUS.tex:544-547`): for `n > 𝒵(d, 𝕜)` unit vectors `τ₁, ..., τₙ` in `𝕜^d` (`d ≥ 1`) and
`m = dim_ℝ(𝕜) / 2`,
`√((n * (m + 1) - d * (m * d + 1)) / ((n - d) * (m * d + 1))) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖`. -/
theorem levenstein_bound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : 1 ≤ d)
    (hn : gerzonBound 𝕜 d < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
        (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
      (offDiagFinPairs n).sup'
        (offDiagFinPairs_nonempty (by have := gerzonBound_ge_self 𝕜 hd; omega))
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) := by
  intro m
  have hdn : d < n := lt_of_gerzonBound_lt 𝕜 hd hn
  have hn2 : 2 ≤ n := two_le_of_gerzonBound_lt 𝕜 hd hn
  set M : ℝ := (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn2)
    (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)
  have hM_nn : 0 ≤ M := by
    obtain ⟨p₀, hp₀⟩ := offDiagFinPairs_nonempty hn2
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun p : Fin n × Fin n ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) hp₀)
  have hm_pos : 0 < m := by
    dsimp only [m]
    have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
    positivity
  have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  have hmd1_pos : 0 < m * (d : ℝ) + 1 := by positivity
  by_cases hd1 : d = 1
  · subst hd1
    have hM1 : 1 ≤ M := by
      have h01 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ offDiagFinPairs n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩
      have hinner1 : ‖⟪τ ⟨0, by omega⟩, τ ⟨1, by omega⟩⟫_𝕜‖ = 1 := by
        have h1 : ‖τ ⟨0, by omega⟩ 0‖ = 1 := by
          have := EuclideanSpace.norm_eq (τ ⟨0, by omega⟩)
          rw [hnorm _, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Real.sqrt_sq (norm_nonneg _)] at this
          exact this.symm
        have h2 : ‖τ ⟨1, by omega⟩ 0‖ = 1 := by
          have := EuclideanSpace.norm_eq (τ ⟨1, by omega⟩)
          rw [hnorm _, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Real.sqrt_sq (norm_nonneg _)] at this
          exact this.symm
        rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          RCLike.inner_apply, norm_mul, RCLike.norm_conj, h1, h2, mul_one]
      exact hinner1 ▸ Finset.le_sup' (f := fun p : Fin n × Fin n ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) h01
    refine (Real.sqrt_le_one.mpr ?_).trans hM1
    rw [div_le_one (mul_pos hnd_pos hmd1_pos)]
    push_cast
    nlinarith
  · have hd2 : 2 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    by_cases hM_large : 2 / (d : ℝ) ≤ M ^ 2
    · have hM_sq_ge :
          ((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
              (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1)) ≤ M ^ 2 := by
        rcases finrank_real_rclike_cases 𝕜 with hfr1 | hfr2
        · have hm_eq : m = 1 / 2 := by dsimp only [m]; rw [hfr1]; norm_num
          rw [hm_eq]
          by_cases hd4 : d ≤ 4
          · refine le_trans ?_ hM_large
            rw [div_le_div_iff₀ (mul_pos hnd_pos (by positivity)) hd_pos]
            have hn_ge : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hdn
            rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl <;>
              (push_cast; nlinarith only [hn_ge])
          · exact levenstein_bound_real_deg4 (by omega) hn hfr1 hnorm hM_large
        · refine le_trans ?_ hM_large
          rw [div_le_div_iff₀ (mul_pos hnd_pos hmd1_pos) hd_pos]
          have hn_ge : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hdn
          have hm_eq : m = 1 := by dsimp only [m]; rw [hfr2]; norm_num
          rw [hm_eq]
          have hd2_cast : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd2
          have hprod : 0 < (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 1) :=
            mul_pos (mul_pos hd_pos (by linarith)) (by positivity)
          nlinarith only [hn_ge, hd2_cast, hprod]
      calc Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
              (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1)))
          ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hM_sq_ge
        _ = M := Real.sqrt_sq hM_nn
    · push Not at hM_large
      have hM_sq_ge := levenstein_bound_small_M hd2 hn hnorm hM_large
      calc Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
              (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1)))
          ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hM_sq_ge
        _ = M := Real.sqrt_sq hM_nn

end Levenstein

end Papers.arxiv_2109_09296
