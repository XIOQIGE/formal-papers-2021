module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_01778.Defs
public import «Papers».arxiv_2101_01778.GeneratorIntertwining
import «Papers».arxiv_2101_01778.FiniteChainEquilibrium

/-!
# Periodic Pattern Generator Limit `\eqref{P_A^rP_B^s}`–`\eqref{Omega^N}`

This module formalizes the finite-circle multi-step operator expansions and uniform $O(N^{-1})$
periodic-pattern generator limit for $(A')^r B^s$: sequential transfer and flip operators,
matrix and generator expansions `\eqref{P_A^rP_B^s}` and `\eqref{Omega_[r,s]}`, box-radius
cutoff stability of $\Omega_{A'}$, $\Omega_B$, and $\Omega_{C'}$, and the $O(N^{-1})$ error
bound comparing $\Omega^N_{[r, s]'} \psi_N f$ with $\psi_N \Omega_{C'} f$.

## Main declarations

- `Papers.arxiv_2101_01778.seqTransferFin`, `Papers.arxiv_2101_01778.seqFlipFin`,
  `Papers.arxiv_2101_01778.seqFlipWeight`: sequential $(A')^r$ and $B^s$ path operators.
- `Papers.arxiv_2101_01778.transMatAPrime_pow_mul_transMatB_pow_apply`,
  `Papers.arxiv_2101_01778.discGenPeriodic_expansion`: expansions `\eqref{P_A^rP_B^s}` and
  `\eqref{Omega_[r,s]}`.
- `Papers.arxiv_2101_01778.infGenCPrime_apply_eq_of_ge`: box-radius cutoff stability of
  $\Omega_{C'}$.
- `Papers.arxiv_2101_01778.discGenPeriodic_psiN_eq_infGenCPrime_add_error`,
  `Papers.arxiv_2101_01778.exists_const_abs_discGenPeriodic_psiN_sub_le_of_support`: uniform
  $O(N^{-1})$ generator approximation `\eqref{Omega^N}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`), Section 3
(``, lines 388–514, `\eqref{P_A^rP_B^s}`, `\eqref{Omega_[r,s]}`,
`\eqref{decomposition}`, and `\eqref{Omega^N}`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2101_01778
open MeasureTheory ProbabilityTheory
noncomputable section

/-! ### Sequential update operators and path weights -/
section SequentialOperators

private def piSuccEquiv {k : ℕ} (α : Type*) : (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl rfl

private def piAtEquiv {r : ℕ} (i₀ : Fin r) (α : Type*) :
    (Fin r → α) ≃ α × ({i : Fin r // i ≠ i₀} → α) where
  toFun f := (f i₀, fun i ↦ f i.1)
  invFun p i := if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := by ext i; dsimp only; split_ifs with h <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun i ↦ by dsimp only; simp [i.2])

private theorem sum_piSucc {k : ℕ} {α : Type*} [Fintype α] (F : (Fin (k + 1) → α) → ℝ) :
    ∑ x : Fin (k + 1) → α, F x = ∑ x₀ : α, ∑ x' : Fin k → α, F (Fin.cons x₀ x') := by
  rw [← Fintype.sum_equiv (piSuccEquiv α).symm (fun p ↦ F (Fin.cons p.1 p.2)) F
    (fun _ ↦ rfl), Fintype.sum_prod_type]

/-- Sequential application of $k$ circular game-$A'$ transfers `transferFin N (x i) (a i)`. -/
def seqTransferFin (N : ℕ) : ∀ {k : ℕ},
    (Fin k → PlayerSite N) → (Fin k → Bool) → (PlayerSite N → Bool) → (PlayerSite N → Bool)
  | 0, _, _, η => η
  | _ + 1, x, a, η =>
      seqTransferFin N (fun i ↦ x i.succ) (fun i ↦ a i.succ) (transferFin N (x 0) (a 0) η)

/-- Zero-step evaluation of `seqTransferFin`. -/
@[simp, grind =] theorem seqTransferFin_zero (N : ℕ) (x : Fin 0 → PlayerSite N)
    (a : Fin 0 → Bool) (η : PlayerSite N → Bool) :
    seqTransferFin N x a η = η := by simp [seqTransferFin]

/-- Inductive step evaluation of `seqTransferFin`. -/
@[simp, grind =] theorem seqTransferFin_succ {N k : ℕ} (x : Fin (k + 1) → PlayerSite N)
    (a : Fin (k + 1) → Bool) (η : PlayerSite N → Bool) : seqTransferFin N x a η =
    seqTransferFin N (fun i ↦ x i.succ) (fun i ↦ a i.succ) (transferFin N (x 0) (a 0) η) := by
  simp [seqTransferFin]

/-- Sequential application of circular single-site spin flips at `y j` whenever `b j = true`. -/
def seqFlipFin (N : ℕ) : ∀ {k : ℕ},
    (Fin k → PlayerSite N) → (Fin k → Bool) → (PlayerSite N → Bool) → (PlayerSite N → Bool)
  | 0, _, _, η => η
  | _ + 1, y, b, η =>
      seqFlipFin N (fun j ↦ y j.succ) (fun j ↦ b j.succ) (if b 0 then flipAt (y 0) η else η)

/-- Zero-step evaluation of `seqFlipFin`. -/
@[simp, grind =] theorem seqFlipFin_zero (N : ℕ) (y : Fin 0 → PlayerSite N) (b : Fin 0 → Bool)
    (η : PlayerSite N → Bool) : seqFlipFin N y b η = η := by simp [seqFlipFin]

/-- Inductive step evaluation of `seqFlipFin`. -/
@[simp, grind =] theorem seqFlipFin_succ {N k : ℕ} (y : Fin (k + 1) → PlayerSite N)
    (b : Fin (k + 1) → Bool) (η : PlayerSite N → Bool) : seqFlipFin N y b η =
    seqFlipFin N (fun j ↦ y j.succ) (fun j ↦ b j.succ) (if b 0 then flipAt (y 0) η else η) := by
  simp [seqFlipFin]

/-- Sequential game-$B$ path probability weight along intermediate states of `seqFlipFin`. -/
def seqFlipWeight (p : Fin 4 → ℝ) (N : ℕ) : ∀ {k : ℕ},
    (Fin k → PlayerSite N) → (Fin k → Bool) → (PlayerSite N → Bool) → ℝ
  | 0, _, _, _ => 1
  | _ + 1, y, b, η => (if b 0 then rateBFin p N (y 0) η else 1 - rateBFin p N (y 0) η) *
      seqFlipWeight p N (fun j ↦ y j.succ) (fun j ↦ b j.succ) (if b 0 then flipAt (y 0) η else η)

/-- Zero-step evaluation of `seqFlipWeight`. -/
@[simp, grind =] theorem seqFlipWeight_zero (p : Fin 4 → ℝ) (N : ℕ) (y : Fin 0 → PlayerSite N)
    (b : Fin 0 → Bool) (η : PlayerSite N → Bool) :
    seqFlipWeight p N y b η = 1 := by simp [seqFlipWeight]

/-- Inductive step evaluation of `seqFlipWeight`. -/
@[simp, grind =] theorem seqFlipWeight_succ (p : Fin 4 → ℝ) {N k : ℕ}
    (y : Fin (k + 1) → PlayerSite N) (b : Fin (k + 1) → Bool) (η : PlayerSite N → Bool) :
    seqFlipWeight p N y b η =
      (if b 0 then rateBFin p N (y 0) η else 1 - rateBFin p N (y 0) η) *
        seqFlipWeight p N (fun j ↦ y j.succ) (fun j ↦ b j.succ)
          (if b 0 then flipAt (y 0) η else η) := by simp [seqFlipWeight]

/-- The circular game-$B$ flip rate `rateBFin` lies in $[0, 1]$ whenever $p_m \in [0, 1]$. -/
theorem rateBFin_mem_Icc {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    rateBFin p N x η ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rateBFin_apply]; have hm := hp (neighborCodeFin N x η)
  split_ifs <;> constructor <;> linarith [hm.1, hm.2]

/-- Every sequential step-$B$ path weight is nonnegative whenever $p_m \in [0, 1]$. -/
theorem seqFlipWeight_nonneg {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    ∀ {k : ℕ} (y : Fin k → PlayerSite N) (b : Fin k → Bool) (η : PlayerSite N → Bool),
      0 ≤ seqFlipWeight p N y b η
  | 0, _, _, _ => by simp
  | _ + 1, y, b, η => by
    rw [seqFlipWeight_succ]; have hr := rateBFin_mem_Icc hp N (y 0) η
    exact mul_nonneg (by split_ifs <;> linarith [hr.1, hr.2]) (seqFlipWeight_nonneg hp N _ _ _)

/-- Every sequential step-$B$ path weight is at most $1$ whenever $p_m \in [0, 1]$. -/
theorem seqFlipWeight_le_one {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    ∀ {k : ℕ} (y : Fin k → PlayerSite N) (b : Fin k → Bool) (η : PlayerSite N → Bool),
      seqFlipWeight p N y b η ≤ 1
  | 0, _, _, _ => by simp
  | _ + 1, y, b, η => by
    rw [seqFlipWeight_succ]; have hr := rateBFin_mem_Icc hp N (y 0) η
    have h0 := seqFlipWeight_nonneg hp N (fun j ↦ y j.succ) (fun j ↦ b j.succ)
      (if b 0 then flipAt (y 0) η else η)
    have h1 := seqFlipWeight_le_one hp N (fun j ↦ y j.succ) (fun j ↦ b j.succ)
      (if b 0 then flipAt (y 0) η else η)
    split_ifs at h0 h1 ⊢ <;> nlinarith [hr.1, hr.2]

/-- Summing `seqFlipWeight` over all flip choice vectors $b \in \mathrm{Bool}^k$ gives $1$. -/
theorem seqFlipWeight_sum_eq_one (p : Fin 4 → ℝ) (N : ℕ) :
    ∀ {k : ℕ} (y : Fin k → PlayerSite N) (η : PlayerSite N → Bool),
      ∑ b : Fin k → Bool, seqFlipWeight p N y b η = 1
  | 0, _, _ => by simp
  | _ + 1, y, η => by
    rw [sum_piSucc]; simp_rw [seqFlipWeight_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum,
      seqFlipWeight_sum_eq_one p N]; simp

end SequentialOperators

/-! ### Coordinate locality lemmas for sequential updates -/
section CoordinateLocality

/-- A single `transferFin N x a` step preserves `w` when $3 \le N$ and
`x ∉ {w, circPred N w, circSucc N w}`. -/
theorem transferFin_eq_of_ne {N : ℕ} (hN : 3 ≤ N) {x w : PlayerSite N}
    (h0 : x ≠ w) (hP : x ≠ circPred N w) (hS : x ≠ circSucc N w)
    (a : Bool) (η : PlayerSite N → Bool) : transferFin N x a η w = η w := by
  have h2 : w ≠ circPred N x := fun h ↦ hS (by rw [← circSucc_circPred N x, ← h])
  have h3 : w ≠ circSucc N x := fun h ↦ hP (by rw [← circPred_circSucc N x, ← h])
  cases a
  · simp [transferFin_false_apply, h2, h0.symm]
  · rw [transferFin_true_apply hN, ite_eq_right_iff.mpr (fun h ↦ absurd h h0.symm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]

/-- `seqTransferFin` preserves `w` when $3 \le N$ and all sites avoid `{w - 1, w, w + 1}`. -/
theorem seqTransferFin_eq_of_forall {N : ℕ} (hN : 3 ≤ N) :
    ∀ {k : ℕ} {x : Fin k → PlayerSite N} {w : PlayerSite N},
      (∀ i, x i ≠ w ∧ x i ≠ circPred N w ∧ x i ≠ circSucc N w) →
      ∀ (a : Fin k → Bool) (η : PlayerSite N → Bool), seqTransferFin N x a η w = η w
  | 0, _, _, _, _, _ => by simp
  | _ + 1, x, w, hx, a, η => by
    rw [seqTransferFin_succ, seqTransferFin_eq_of_forall hN (fun i ↦ hx i.succ)]
    exact transferFin_eq_of_ne hN (hx 0).1 (hx 0).2.1 (hx 0).2.2 (a 0) η

/-- `seqFlipFin` preserves `w` whenever every active flip site differs from `w`. -/
theorem seqFlipFin_eq_of_forall {N : ℕ} :
    ∀ {k : ℕ} {y : Fin k → PlayerSite N} {b : Fin k → Bool} {w : PlayerSite N},
      (∀ j, b j = false ∨ y j ≠ w) → ∀ (η : PlayerSite N → Bool), seqFlipFin N y b η w = η w
  | 0, _, _, _, _, _ => by simp
  | _ + 1, y, b, w, hy, η => by
    rw [seqFlipFin_succ, seqFlipFin_eq_of_forall (fun j ↦ hy j.succ)]
    rcases hy 0 with hb | hne
    · simp [hb]
    · split_ifs; exacts [flipAt_of_ne η hne.symm, rfl]

/-- `seqFlipFin` with a single active flip at `j₀` agrees with `flipAt w η` (when `y j₀ = w`)
if all other active flip sites avoid `w`. -/
theorem seqFlipFin_eq_single_of_forall {N : ℕ} :
    ∀ {k : ℕ} {y : Fin k → PlayerSite N} {b : Fin k → Bool} {j₀ : Fin k} {w : PlayerSite N},
      b j₀ = true → (∀ j ≠ j₀, b j = false ∨ y j ≠ w) →
      ∀ (η : PlayerSite N → Bool), seqFlipFin N y b η w = if y j₀ = w then !η w else η w
  | 0, _, _, j₀, _, _, _, _ => j₀.elim0
  | _ + 1, y, b, j₀, w, hb0, hy, η => by
    revert hb0 hy; refine Fin.cases ?_ ?_ j₀
    · intro hb0' hy'
      rw [seqFlipFin_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hb0' h),
        seqFlipFin_eq_of_forall (fun j ↦ hy' j.succ (Fin.succ_ne_zero j)), flipAt_apply]
      by_cases hyw : y 0 = w <;> simp [hyw, Ne.symm]
    · intro j' hbj' hy'
      rw [seqFlipFin_succ, seqFlipFin_eq_single_of_forall (y := fun l ↦ y l.succ)
        (b := fun l ↦ b l.succ) hbj' (fun l hl ↦ hy' l.succ (fun h ↦ hl (Fin.succ_inj.mp h)))]
      rcases hy' 0 (Fin.succ_ne_zero j').symm with hb0f | hne0
      · simp [hb0f]
      · by_cases hb0t : b 0 = true
        · simp only [hb0t, ↓reduceIte, flipAt_of_ne η (Ne.symm hne0)]
        · simp [hb0t]

/-- For $N \ge 2K + 4$, `transferFin N u a` with `K < u.1.natAbs` preserves $[-(K-1), K-1]$. -/
theorem transferFin_eq_of_outside {K N : ℕ} (hN : 2 * K + 4 ≤ N) {u z : PlayerSite N}
    (hu : K < u.1.natAbs) (hz : -((K : ℤ) - 1) ≤ z.1 ∧ z.1 ≤ (K : ℤ) - 1)
    (a : Bool) (η : PlayerSite N → Bool) : transferFin N u a η z = η z := by
  have hl := leftIndex_le_of_two_mul_add_four_le hN
  have hr := le_rightIndex_of_two_mul_add_four_le hN
  exact transferFin_eq_of_ne (by omega : 3 ≤ N) (fun h ↦ by subst h; omega)
    (fun h ↦ by
      have hv := congrArg Subtype.val h; rw [circPred_val_of_ne z (by omega)] at hv; omega)
    (fun h ↦ by
      have hv := congrArg Subtype.val h; rw [circSucc_val_of_ne z (by omega)] at hv; omega) a η

/-- For $N \ge 2K + 4$, `seqTransferFin` preserves $[-(K - 1), K - 1]$ when all sites have
`K < (x i).1.natAbs`. -/
theorem seqTransferFin_eq_of_outside {K N : ℕ} (hN : 2 * K + 4 ≤ N) :
    ∀ {k : ℕ} {x : Fin k → PlayerSite N} (_hx : ∀ i, K < (x i).1.natAbs)
      (a : Fin k → Bool) (η : PlayerSite N → Bool)
      {z : PlayerSite N} (_hz : -((K : ℤ) - 1) ≤ z.1 ∧ z.1 ≤ (K : ℤ) - 1),
      seqTransferFin N x a η z = η z
  | 0, _, _, _, _, _, _ => by simp
  | _ + 1, x, hx, a, η, z, hz => by
    rw [seqTransferFin_succ, seqTransferFin_eq_of_outside hN (fun i ↦ hx i.succ) _ _ hz,
      transferFin_eq_of_outside hN (hx 0) hz]

/-- For $N \ge 2K + 4$, if all sites except `i₀` lie outside $[-K, K]$, then on $[-(K-1), K-1]$
`seqTransferFin` agrees with the single transfer at `i₀`. -/
theorem seqTransferFin_eq_single_of_outside {K N : ℕ} (hN : 2 * K + 4 ≤ N) :
    ∀ {k : ℕ} {x : Fin k → PlayerSite N} {i₀ : Fin k}
      (_hx : ∀ i ≠ i₀, K < (x i).1.natAbs) (a : Fin k → Bool) (η : PlayerSite N → Bool)
      {z : PlayerSite N} (_hz : -((K : ℤ) - 1) ≤ z.1 ∧ z.1 ≤ (K : ℤ) - 1),
      seqTransferFin N x a η z = transferFin N (x i₀) (a i₀) η z
  | 0, _, i₀, _, _, _, _, _ => i₀.elim0
  | _ + 1, x, i₀, hx, a, η, z, hz => by
    revert hx; refine Fin.cases ?_ ?_ i₀
    · intro hx'; rw [seqTransferFin_succ,
        seqTransferFin_eq_of_outside hN (fun i ↦ hx' i.succ (Fin.succ_ne_zero i)) _ _ hz]
    · intro i' hx'; rw [seqTransferFin_succ, seqTransferFin_eq_single_of_outside hN
        (fun l hl ↦ hx' l.succ (fun h ↦ hl (Fin.succ_inj.mp h))) _ _ hz]
      have heq := transferFin_eq_of_outside hN (hx' 0 (Fin.succ_ne_zero i').symm) hz (a 0) η
      cases a i'.succ
      · simp only [transferFin_false_apply, heq]
      · rw [transferFin_true_apply (by omega : 3 ≤ N),
          transferFin_true_apply (by omega : 3 ≤ N), heq]

/-- `seqFlipFin` preserves $[-K, K]$ when every active flip site has `K < (y j).1.natAbs`. -/
theorem seqFlipFin_eq_of_outside {K N : ℕ} {k : ℕ} {y : Fin k → PlayerSite N} {b : Fin k → Bool}
    (hy : ∀ j, b j = false ∨ K < (y j).1.natAbs) (η : PlayerSite N → Bool)
    {z : PlayerSite N} (hz : z.1.natAbs ≤ K) : seqFlipFin N y b η z = η z :=
  seqFlipFin_eq_of_forall (fun j ↦ (hy j).imp_right fun hgt h ↦ by subst h; omega) η

/-- If `b j₀ = true` and every other active flip site has `K < (y j).1.natAbs`, then on $[-K, K]$
`seqFlipFin` agrees with `flipAt (y j₀) η`. -/
theorem seqFlipFin_eq_single_of_outside {K N : ℕ} {k : ℕ} {y : Fin k → PlayerSite N}
    {b : Fin k → Bool} {j₀ : Fin k} (hb0 : b j₀ = true)
    (hy : ∀ j ≠ j₀, b j = false ∨ K < (y j).1.natAbs) (η : PlayerSite N → Bool)
    {z : PlayerSite N} (_hz : z.1.natAbs ≤ K) : seqFlipFin N y b η z = flipAt (y j₀) η z := by
  rw [seqFlipFin_eq_single_of_forall (y := y) (w := z) hb0
    (fun j hj ↦ (hy j hj).imp_right fun hgt h ↦ by subst h; omega) η, flipAt_apply]
  by_cases h : y j₀ = z <;> simp [h, Ne.symm]

end CoordinateLocality

/-! ### Multi-step matrix expansions `\eqref{P_A^rP_B^s}` and `\eqref{Omega_[r,s]}` -/
section PeriodicExpansion

/-- Exact combinatorial expansion of $(\mathbf{P}_{A'}^r)(\eta_0, \eta_1)$ for all $r, N$. -/
theorem transMatAPrime_pow_apply (r N : ℕ) (η₀ η₁ : PlayerSite N → Bool) :
    (transMatAPrime N ^ r) η₀ η₁ = (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ r)) *
      ∑ a : Fin r → Bool, ∑ x : Fin r → PlayerSite N,
        if seqTransferFin N x a η₀ = η₁ then (1 : ℝ) else 0 := by
  induction r generalizing η₀ with
  | zero => rw [pow_zero, Matrix.one_apply, pow_zero, pow_zero, mul_one, div_one, one_mul,
      Fintype.sum_unique, Fintype.sum_unique]; simp
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]; simp_rw [transMatAPrime_apply, ih, mul_mul_mul_comm,
      ← Finset.mul_sum]
    rw [show (1 / (2 * (N : ℝ))) * (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ r)) =
        1 / ((2 : ℝ) ^ (r + 1) * (N : ℝ) ^ (r + 1)) by rw [pow_succ', pow_succ']; ring]
    congr 1; simp_rw [Finset.sum_mul, add_mul]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte]; symm; rw [sum_piSucc]
    simp_rw [sum_piSucc (α := PlayerSite N), seqTransferFin_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_bool, add_comm]; congr 1 <;> exact Finset.sum_comm

/-- Exact combinatorial expansion of $(\mathbf{P}_B^s)(\eta_0, \eta_1)$ for all $s, N$. -/
theorem transMatB_pow_apply (p : Fin 4 → ℝ) (s N : ℕ) (η₀ η₁ : PlayerSite N → Bool) :
    (transMatB p N ^ s) η₀ η₁ = (1 / (N : ℝ) ^ s) *
      ∑ b : Fin s → Bool, ∑ y : Fin s → PlayerSite N,
        seqFlipWeight p N y b η₀ * (if seqFlipFin N y b η₀ = η₁ then (1 : ℝ) else 0) := by
  induction s generalizing η₀ with
  | zero => rw [pow_zero, Matrix.one_apply, pow_zero, div_one, one_mul,
      Fintype.sum_unique, Fintype.sum_unique]; simp
  | succ s ih =>
    rw [pow_succ', Matrix.mul_apply]; simp_rw [transMatB_apply, ih, mul_mul_mul_comm,
      ← Finset.mul_sum]
    rw [show (1 / (N : ℝ)) * (1 / (N : ℝ) ^ s) = 1 / (N : ℝ) ^ (s + 1) by rw [pow_succ']; ring]
    congr 1; simp_rw [Finset.sum_mul, add_mul]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte]; symm; rw [sum_piSucc]
    simp_rw [sum_piSucc (α := PlayerSite N), seqFlipWeight_succ, seqFlipFin_succ,
      Fin.cons_zero, Fin.cons_succ, mul_assoc]
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum]
    rw [add_comm]; congr 1 <;>
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

/-- Multi-step transition probability expansion of
$(\mathbf{P}_{A'}^r \mathbf{P}_B^s)(\eta_0, \eta_1)$ in terms of `seqTransferFin`, `seqFlipFin`,
and `seqFlipWeight` for all $r, s, N \in \mathbb{N}$. -/
theorem transMatAPrime_pow_mul_transMatB_pow_apply (p : Fin 4 → ℝ) (r s N : ℕ)
    (η₀ η₁ : PlayerSite N → Bool) :
    (transMatAPrime N ^ r * transMatB p N ^ s) η₀ η₁ =
      (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s))) *
        ∑ a : Fin r → Bool, ∑ b : Fin s → Bool,
          ∑ x : Fin r → PlayerSite N, ∑ y : Fin s → PlayerSite N,
            seqFlipWeight p N y b (seqTransferFin N x a η₀) *
              (if seqFlipFin N y b (seqTransferFin N x a η₀) = η₁ then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]; simp_rw [transMatAPrime_pow_apply r N, transMatB_pow_apply p s N,
    mul_mul_mul_comm, ← Finset.mul_sum]
  rw [show (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ r)) * (1 / (N : ℝ) ^ s) =
      1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s)) by rw [pow_add]; ring]
  congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_comm

/-- Sequential path-sum expansion of the rescaled periodic-pattern discrete generator
$(\Omega^N_{[r, s]'} f)(\eta_0)$ for $r + s \ge 1$ and $N \ge 1$. -/
theorem discGenPeriodic_expansion (p : Fin 4 → ℝ) {r s N : ℕ} (hrs : 1 ≤ r + s)
    (hN : 1 ≤ N) (f : (PlayerSite N → Bool) → ℝ) (η₀ : PlayerSite N → Bool) :
    discGenPeriodic p r s N f η₀ =
      (1 / (((r : ℝ) + (s : ℝ)) * (2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 1))) *
        ∑ a : Fin r → Bool, ∑ b : Fin s → Bool,
          ∑ x : Fin r → PlayerSite N, ∑ y : Fin s → PlayerSite N,
            seqFlipWeight p N y b (seqTransferFin N x a η₀) *
              (f (seqFlipFin N y b (seqTransferFin N x a η₀)) - f η₀) := by
  have hrs_pos : (0 : ℝ) < (r : ℝ) + (s : ℝ) := by exact_mod_cast (by omega : 0 < r + s)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (N : ℝ) ^ (r + s) = (N : ℝ) * (N : ℝ) ^ (r + s - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r + s ≠ 0)
    rw [hm, pow_succ', Nat.succ_sub_one]
  have hc : ((N : ℝ) / ((r : ℝ) + (s : ℝ))) * (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s))) =
      1 / (((r : ℝ) + (s : ℝ)) * (2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 1)) := by rw [hpow]; field_simp
  rw [discGenPeriodic_apply]; simp_rw [transMatAPrime_pow_mul_transMatB_pow_apply p r s N,
    mul_left_comm (f _ - f η₀), ← Finset.mul_sum, ← mul_assoc, hc, mul_assoc]
  congr 1; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

end PeriodicExpansion

/-! ### Box-radius stability of $\Omega_{A'}$, $\Omega_B$, and $\Omega_{C'}$ -/
section RadiusMonotonicity

/-- Two-sided $\Omega_{A'}$ is independent of cutoff $M \ge K + 1$ for $f$ supported in
$[-K, K]$. -/
theorem infGenAPrimeTwoSided_eq_of_ge {K M : ℕ} (hKM : K + 1 ≤ M) {f : (ℤ → Bool) → ℝ}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f) (η : ℤ → Bool) :
    infGenAPrimeTwoSided M f η = infGenAPrimeTwoSided (K + 1) f η := by
  have hsub : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) ⊆
      Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.Icc_subset_Icc (by omega) (by omega)
  rw [infGenAPrimeTwoSided_apply, infGenAPrimeTwoSided_apply, ← Finset.sum_subset hsub]
  intro x _ hnot; rw [Finset.mem_Icc] at hnot; push Not at hnot
  have hmemF : x < -(K : ℤ) ∨ (K : ℤ) + 1 < x :=
    if hlt : x < -((K : ℤ) + 1) then Or.inl (by omega)
    else Or.inr (by have := hnot (by omega); omega)
  have hmemT : x < -((K : ℤ) + 1) ∨ (K : ℤ) < x :=
    if hlt : x < -((K : ℤ) + 1) then Or.inl hlt
    else Or.inr (by have := hnot (by omega); omega)
  rw [transferInf_false_eq_of_notMem hf hmemF η, transferInf_true_eq_of_notMem hf hmemT η]; ring

/-- $\Omega_{A'}$ is independent of cutoff $M \ge K + 1$ for $f$ supported in $[-K, K]$. -/
theorem infGenAPrime_eq_of_ge {K M : ℕ} (hKM : K + 1 ≤ M) {f : (ℤ → Bool) → ℝ}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f) (η : ℤ → Bool) :
    infGenAPrime M f η = infGenAPrime (K + 1) f η := by
  rw [← infGenAPrimeTwoSided_eq_infGenAPrime hKM hf η,
    infGenAPrimeTwoSided_eq_of_ge hKM hf η, infGenAPrimeTwoSided_eq_infGenAPrime le_rfl hf η]

/-- $\Omega_B$ is independent of cutoff $M \ge K + 1$ for $f$ supported in $[-K, K]$. -/
theorem infGenB_eq_of_ge (p : Fin 4 → ℝ) {K M : ℕ} (hKM : K + 1 ≤ M) {f : (ℤ → Bool) → ℝ}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f) (η : ℤ → Bool) :
    infGenB p M f η = infGenB p (K + 1) f η := by
  have hsub : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) ⊆
      Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.Icc_subset_Icc (by omega) (by omega)
  rw [infGenB_apply, infGenB_apply, ← Finset.sum_subset hsub]
  intro x _ hnot; rw [Finset.mem_Icc] at hnot; push Not at hnot
  have hmem : x < -(K : ℤ) ∨ (K : ℤ) < x :=
    if hlt : x < -(K : ℤ) then Or.inl hlt else Or.inr (by have := hnot (by omega); omega)
  rw [flipAt_eq_of_notMem hf hmem η, sub_self, mul_zero]

/-- $\Omega_{C'}$ is independent of cutoff $M \ge K + 1$ for $f$ supported in $[-K, K]$. -/
theorem infGenCPrime_apply_eq_of_ge (p : Fin 4 → ℝ) (γ : ℝ) {K M : ℕ} (hKM : K + 1 ≤ M)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    (η : ℤ → Bool) : infGenCPrime p γ M f η = infGenCPrime p γ (K + 1) f η := by
  rw [infGenCPrime_apply, infGenAPrime_eq_of_ge hKM hf η, infGenB_eq_of_ge p hKM hf η,
    infGenCPrime_apply]

end RadiusMonotonicity

/-! ### Neighborhoods, box partition, and cardinality bounds -/
section BoxDecompositionAndCounting

private def insideBox (K N : ℕ) : Finset (PlayerSite N) :=
  Finset.univ.filter fun u : PlayerSite N ↦ u.1.natAbs ≤ K

private def outsideBox (K N : ℕ) : Finset (PlayerSite N) :=
  Finset.univ.filter fun u : PlayerSite N ↦ K < u.1.natAbs

private theorem card_insideBox {K N : ℕ} (hN : 2 * K + 4 ≤ N) :
    (insideBox K N).card = 2 * K + 1 := by
  have hl := leftIndex_le_of_two_mul_add_four_le hN
  have hr := le_rightIndex_of_two_mul_add_four_le hN
  have hbij : (insideBox K N).card = (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := by
    refine Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ Finset.mem_Icc.mpr (by
        simp only [insideBox, Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_)
    rw [Finset.mem_Icc] at hz
    have hmem : z ∈ playerFinset N := (mem_playerFinset_iff N z).mpr ⟨by omega, by omega⟩
    exact ⟨⟨z, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, rfl⟩
  rw [hbij, Int.card_Icc]; omega

private theorem card_outsideBox {K N : ℕ} (hN : 2 * K + 4 ≤ N) :
    (outsideBox K N).card = N - (2 * K + 1) := by
  have hdisj : Disjoint (insideBox K N) (outsideBox K N) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have htot := Finset.card_union_of_disjoint hdisj
  rw [show insideBox K N ∪ outsideBox K N = Finset.univ from by
      ext u; simp [insideBox, outsideBox, le_or_gt],
    Finset.card_univ, card_playerSite (by omega : 1 ≤ N), card_insideBox hN] at htot; omega

/-- Three-site circular neighborhood $\{z - 1, z, z + 1\}$. -/
def nbhd3Finset (N : ℕ) (z : PlayerSite N) : Finset (PlayerSite N) :=
  {circPred N z, z, circSucc N z}

/-- Membership characterization of `nbhd3Finset`. -/
@[simp, grind =] theorem mem_nbhd3Finset (N : ℕ) (w z : PlayerSite N) :
    w ∈ nbhd3Finset N z ↔ w = circPred N z ∨ w = z ∨ w = circSucc N z := by simp [nbhd3Finset]

/-- Five-site circular neighborhood $\{z - 2, z - 1, z, z + 1, z + 2\}$. -/
def nbhd5Finset (N : ℕ) (z : PlayerSite N) : Finset (PlayerSite N) :=
  {circPred N (circPred N z), circPred N z, z, circSucc N z, circSucc N (circSucc N z)}

/-- Membership characterization of `nbhd5Finset`. -/
@[simp, grind =] theorem mem_nbhd5Finset (N : ℕ) (w z : PlayerSite N) :
    w ∈ nbhd5Finset N z ↔ w = circPred N (circPred N z) ∨ w = circPred N z ∨ w = z ∨
      w = circSucc N z ∨ w = circSucc N (circSucc N z) := by simp [nbhd5Finset]

private theorem card_nbhd3Finset_le (N : ℕ) (z : PlayerSite N) : (nbhd3Finset N z).card ≤ 3 := by
  rw [nbhd3Finset]; exact le_trans (Finset.card_insert_le _ _)
    (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))

private theorem card_nbhd5Finset_le (N : ℕ) (z : PlayerSite N) : (nbhd5Finset N z).card ≤ 5 := by
  rw [nbhd5Finset]; refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  exact le_trans (Finset.card_insert_le _ _) (by simp)

private theorem notMem_nbhd5Finset {N : ℕ} {x z : PlayerSite N} (hx : x ∉ nbhd5Finset N z) :
    ∀ w ∈ nbhd3Finset N z, x ≠ w ∧ x ≠ circPred N w ∧ x ≠ circSucc N w := by
  simp only [mem_nbhd5Finset, mem_nbhd3Finset, not_or] at hx ⊢
  intro w hw; rcases hw with rfl | rfl | rfl
  · exact ⟨hx.2.1, hx.1, by simpa using hx.2.2.1⟩
  · exact ⟨hx.2.2.1, hx.2.1, hx.2.2.2.1⟩
  · exact ⟨hx.2.2.2.1, by simpa using hx.2.2.1, hx.2.2.2.2⟩

private theorem rateBFin_eq_of_eq_on_nbhd3 (p : Fin 4 → ℝ) {N : ℕ} {z : PlayerSite N}
    {η η₀ : PlayerSite N → Bool} (hη : ∀ w ∈ nbhd3Finset N z, η w = η₀ w) :
    rateBFin p N z η = rateBFin p N z η₀ := by
  simp [rateBFin_apply, neighborCodeFin_apply, hη (circPred N z) (by simp), hη z (by simp),
    hη (circSucc N z) (by simp)]

/-- When all step-$B$ flips avoid the 3-neighborhood of `y j₀` and `η` agrees with `η₀` on that
neighborhood, summing `seqFlipWeight` over `{b | b j₀ = true}` equals `rateBFin p N (y j₀) η₀`. -/
theorem sum_seqFlipWeight_filter_eq_rateBFin (p : Fin 4 → ℝ) (N : ℕ) :
    ∀ {k : ℕ} (j₀ : Fin k) (y : Fin k → PlayerSite N) (η η₀ : PlayerSite N → Bool),
      (∀ w ∈ nbhd3Finset N (y j₀), η w = η₀ w) → (∀ j ≠ j₀, y j ∉ nbhd3Finset N (y j₀)) →
      (∑ b : Fin k → Bool, if b j₀ then seqFlipWeight p N y b η else 0) =
        rateBFin p N (y j₀) η₀
  | 0, j₀, _, _, _, _, _ => j₀.elim0
  | k + 1, j₀, y, η, η₀, hη, hy => by
    revert hη hy; refine Fin.cases ?_ ?_ j₀
    · intro hη' _; rw [sum_piSucc, Fintype.sum_bool]
      simp only [Fin.cons_zero, ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, add_zero]
      simp_rw [seqFlipWeight_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [↓reduceIte, ← Finset.mul_sum, seqFlipWeight_sum_eq_one, mul_one]
      exact rateBFin_eq_of_eq_on_nbhd3 p hη'
    · intro j' hη' hy'; rw [sum_piSucc, Fintype.sum_bool]; simp only [Fin.cons_succ]
      simp_rw [seqFlipWeight_succ, Fin.cons_zero, Fin.cons_succ]
      have h0 : y 0 ∉ nbhd3Finset N (y j'.succ) := hy' 0 (Fin.succ_ne_zero j').symm
      have hy_sub : ∀ l ≠ j', y l.succ ∉ nbhd3Finset N (y j'.succ) :=
        fun l hl ↦ hy' l.succ (fun h ↦ hl (Fin.succ_inj.mp h))
      have hη_flip : ∀ w ∈ nbhd3Finset N (y j'.succ), flipAt (y 0) η w = η₀ w := fun w hw ↦ by
        rw [flipAt_of_ne η (fun h : w = y 0 ↦ h0 (h ▸ hw)), hη' w hw]
      have hpull : ∀ (ζ : PlayerSite N → Bool) (r₀ : ℝ),
          (∑ b' : Fin k → Bool, if b' j' then r₀ * seqFlipWeight p N (fun l ↦ y l.succ) b' ζ
            else 0) = r₀ * ∑ b' : Fin k → Bool,
            if b' j' then seqFlipWeight p N (fun l ↦ y l.succ) b' ζ else 0 := fun _ _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      simp only [↓reduceIte, Bool.false_eq_true, hpull,
        sum_seqFlipWeight_filter_eq_rateBFin p N j' _ _ η₀ hη_flip hy_sub,
        sum_seqFlipWeight_filter_eq_rateBFin p N j' _ _ η₀ hη' hy_sub]; ring

private theorem card_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase i₀) (by simp),
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]

private theorem card_subtype_ne_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {i₁ i₂ : ι}
    (hne : i₁ ≠ i₂) : Fintype.card {i : ι // i ≠ i₁ ∧ i ≠ i₂} = Fintype.card ι - 2 := by
  rw [Fintype.card_of_subtype ((Finset.univ.erase i₁).erase i₂) (by simp [and_comm]),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ]; omega

private abbrev SitePair (r s N : ℕ) : Type := (Fin r → PlayerSite N) × (Fin s → PlayerSite N)
private def siteEval {r s N : ℕ} (q : SitePair r s N) : Fin r ⊕ Fin s → PlayerSite N :=
  Sum.elim q.1 q.2
private theorem siteEval_mk {r s N : ℕ} (fn : Fin r ⊕ Fin s → PlayerSite N) (idx) :
    siteEval (fun i ↦ fn (Sum.inl i), fun j ↦ fn (Sum.inr j)) idx = fn idx := by cases idx <;> rfl
private def smallSet (K : ℕ) {r s N : ℕ} (q : SitePair r s N) : Finset (Fin r ⊕ Fin s) :=
  Finset.univ.filter fun idx : Fin r ⊕ Fin s ↦ (siteEval q idx).1.natAbs ≤ K

private theorem card_filter_dep_le {Ω α₁ α₂ γ : Type*} [Fintype Ω] [Fintype γ]
    [DecidableEq α₁] [DecidableEq α₂] (S : Finset α₁) (A : α₁ → Finset α₂) {M : ℕ}
    (hA : ∀ u, (A u).card ≤ M) (p₁ : Ω → α₁) (p₂ : Ω → α₂) (rest : Ω → γ)
    (hinj : ∀ ω₁ ω₂, p₁ ω₁ = p₁ ω₂ → p₂ ω₁ = p₂ ω₂ → rest ω₁ = rest ω₂ → ω₁ = ω₂) :
    (Finset.univ.filter fun ω ↦ p₁ ω ∈ S ∧ p₂ ω ∈ A (p₁ ω)).card ≤
      S.card * M * Fintype.card γ := by
  let F := Finset.univ.filter fun ω ↦ p₁ ω ∈ S ∧ p₂ ω ∈ A (p₁ ω)
  let f : ↥F → ((u : ↥S) × ↥(A u.1)) × γ := fun ω ↦
    have h := (Finset.mem_filter.mp ω.2).2; (⟨⟨p₁ ω.1, h.1⟩, ⟨p₂ ω.1, h.2⟩⟩, rest ω.1)
  have hfinj : Function.Injective f := fun ω₁ ω₂ h ↦ Subtype.ext (hinj ω₁.1 ω₂.1
    (congrArg (fun t ↦ t.1.1.1) h) (congrArg (fun t ↦ t.1.2.1) h) (congrArg Prod.snd h))
  calc F.card = Fintype.card ↥F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card (((u : ↥S) × ↥(A u.1)) × γ) := Fintype.card_le_of_injective f hfinj
    _ = (∑ u : ↥S, (A u.1).card) * Fintype.card γ := by simp [Fintype.card_sigma]
    _ ≤ (S.card * M) * Fintype.card γ := Nat.mul_le_mul_right _ (by
        simpa [Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_card_nsmul Finset.univ (fun u : ↥S ↦ (A u.1).card) M fun u _ ↦ hA u.1)

private theorem card_dep_siteEval_le {K N r s M : ℕ} (hN : 2 * K + 4 ≤ N)
    {idx₀ idx : Fin r ⊕ Fin s} (hne : idx ≠ idx₀) (A : PlayerSite N → Finset (PlayerSite N))
    (hA : ∀ u, (A u).card ≤ M) :
    (Finset.univ.filter fun q : SitePair r s N ↦
        siteEval q idx₀ ∈ insideBox K N ∧ siteEval q idx ∈ A (siteEval q idx₀)).card ≤
      (2 * K + 1) * M * N ^ (r + s - 2) := by
  have hle := card_filter_dep_le (insideBox K N) A hA (fun q : SitePair r s N ↦ siteEval q idx₀)
    (fun q ↦ siteEval q idx) (fun q (t : {t : Fin r ⊕ Fin s // t ≠ idx₀ ∧ t ≠ idx}) ↦
      siteEval q t.1)
    (fun q₁ q₂ h1 h2 hr ↦ by
      have hall : ∀ t, siteEval q₁ t = siteEval q₂ t := fun t ↦ by
        by_cases ht0 : t = idx₀
        · exact ht0 ▸ h1
        · by_cases ht1 : t = idx
          · exact ht1 ▸ h2
          · exact congrFun hr ⟨t, ht0, ht1⟩
      exact Prod.ext (funext fun i ↦ hall (Sum.inl i)) (funext fun j ↦ hall (Sum.inr j)))
  rw [card_insideBox hN, Fintype.card_fun, card_subtype_ne_ne hne.symm, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, card_playerSite (by omega : 1 ≤ N)] at hle; exact hle

private theorem card_twoOrMore_le {K N r s : ℕ} (hN : 2 * K + 4 ≤ N) :
    (Finset.univ.filter fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card).card ≤
      (r + s) ^ 2 * (2 * K + 1) ^ 2 * N ^ (r + s - 2) := by
  let U : Finset (SitePair r s N) :=
    (Finset.univ ×ˢ Finset.univ).biUnion fun p : (Fin r ⊕ Fin s) × (Fin r ⊕ Fin s) ↦
      if p.1 = p.2 then ∅ else Finset.univ.filter fun q : SitePair r s N ↦
        siteEval q p.1 ∈ insideBox K N ∧ siteEval q p.2 ∈ insideBox K N
  have hsub : (Finset.univ.filter fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card) ⊆ U := by
    intro q hq
    obtain ⟨idx₁, h₁, idx₂, h₂, hne⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp hq).2
    rw [smallSet, Finset.mem_filter] at h₁ h₂
    refine Finset.mem_biUnion.mpr ⟨(idx₁, idx₂), Finset.mem_univ _, ?_⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂.2⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le
    (le_trans (Finset.sum_le_card_nsmul _ _ ((2 * K + 1) ^ 2 * N ^ (r + s - 2)) fun p _ ↦ ?_)
      (by simp [Fintype.card_sum, sq, mul_assoc])))
  split_ifs with h
  · simp
  · simpa [sq, mul_assoc] using card_dep_siteEval_le hN (Ne.symm h) (fun _ ↦ insideBox K N)
      (fun _ ↦ le_of_eq (card_insideBox hN))

end BoxDecompositionAndCounting

/-! ### Generator decomposition `\eqref{decomposition}` and `\eqref{Omega^N}` -/
section PeriodicGeneratorApproximation

private def singleSiteFinset (K r s N : ℕ) (idx₀ : Fin r ⊕ Fin s) : Finset (SitePair r s N) :=
  Finset.univ.filter fun q ↦ smallSet K q = {idx₀}

private theorem mem_singleSiteFinset_iff {K r s N : ℕ} {idx₀ : Fin r ⊕ Fin s}
    {q : SitePair r s N} : q ∈ singleSiteFinset K r s N idx₀ ↔
      (siteEval q idx₀).1.natAbs ≤ K ∧ ∀ idx ≠ idx₀, K < (siteEval q idx).1.natAbs := by
  simp only [singleSiteFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.eq_singleton_iff_unique_mem, smallSet]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, fun idx hne ↦ by by_contra hle; exact hne (h1 idx (by omega))⟩,
    fun ⟨h0, h1⟩ ↦ ⟨h0, fun idx hi ↦ by by_contra hne; have := h1 idx hne; omega⟩⟩

private def goodBFinset (K r s N : ℕ) (j₀ : Fin s) : Finset (SitePair r s N) :=
  (singleSiteFinset K r s N (Sum.inr j₀)).filter fun q ↦
    (∀ i, q.1 i ∉ nbhd5Finset N (q.2 j₀)) ∧ (∀ j ≠ j₀, q.2 j ∉ nbhd3Finset N (q.2 j₀))

private theorem sum_split_smallCount (K r s N : ℕ) (g : SitePair r s N → ℝ) :
    (∑ q : SitePair r s N, g q) =
      (∑ q ∈ Finset.univ.filter (fun q : SitePair r s N ↦ (smallSet K q).card = 0), g q) +
      (∑ i₀ : Fin r, ∑ q ∈ singleSiteFinset K r s N (Sum.inl i₀), g q) +
      (∑ j₀ : Fin s, ∑ q ∈ singleSiteFinset K r s N (Sum.inr j₀), g q) +
      (∑ q ∈ Finset.univ.filter (fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card), g q) := by
  let S0 := Finset.univ.filter fun q : SitePair r s N ↦ (smallSet K q).card = 0
  let S1 := Finset.univ.filter fun q : SitePair r s N ↦ (smallSet K q).card = 1
  let S2 := Finset.univ.filter fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card
  have hS1 : S1 = Finset.univ.biUnion (singleSiteFinset K r s N) := by
    ext q; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      singleSiteFinset, Finset.card_eq_one]
  have hsum1 : (∑ q ∈ S1, g q) =
      (∑ i₀ : Fin r, ∑ q ∈ singleSiteFinset K r s N (Sum.inl i₀), g q) +
      (∑ j₀ : Fin s, ∑ q ∈ singleSiteFinset K r s N (Sum.inr j₀), g q) := by
    rw [hS1, Finset.sum_biUnion, Fintype.sum_sum_type]
    intro a _ b _ hne; refine Finset.disjoint_left.mpr fun q hqa hqb ↦ hne ?_
    simp only [singleSiteFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hqa hqb
    exact Finset.singleton_injective (hqa.symm.trans hqb)
  have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd02 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun q hq hq2 ↦ by
    rw [Finset.mem_union] at hq; rw [Finset.mem_filter] at hq2
    rcases hq with h | h <;> rw [Finset.mem_filter] at h <;> omega
  have huniv : S0 ∪ S1 ∪ S2 = Finset.univ := by
    ext q; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; omega
  rw [← Finset.sum_congr huniv (fun _ _ ↦ rfl), Finset.sum_union hd02, Finset.sum_union hd01,
    hsum1]; ring

private theorem psiN_eq_of_eq_on_box {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-((K : ℤ) - 2)) ((K : ℤ) - 2)) f)
    {η₁ η₂ : PlayerSite N → Bool}
    (heq : ∀ z : PlayerSite N, -((K : ℤ) - 1) ≤ z.1 ∧ z.1 ≤ (K : ℤ) - 1 → η₁ z = η₂ z) :
    psiN N f η₁ = psiN N f η₂ := by
  have hl := leftIndex_le_of_two_mul_add_four_le hN
  have hr := le_rightIndex_of_two_mul_add_four_le hN
  rw [psiN_apply, psiN_apply]; refine hf fun y hy ↦ ?_; rw [Finset.mem_Icc] at hy
  have hymem : y ∈ playerFinset N := (mem_playerFinset_iff N y).mpr ⟨by omega, by omega⟩
  rw [embedConfig_of_mem _ hymem, embedConfig_of_mem _ hymem]
  exact heq ⟨y, hymem⟩ ⟨by simp; omega, by simp; omega⟩

private theorem singleSite_sum_eval {K r s N : ℕ} (hN : 2 * K + 4 ≤ N)
    (idx₀ : Fin r ⊕ Fin s) (G : PlayerSite N → ℝ) :
    (∑ q ∈ singleSiteFinset K r s N idx₀, G (siteEval q idx₀)) =
      ((N - (2 * K + 1) : ℕ) : ℝ) ^ (r + s - 1) * ∑ u ∈ insideBox K N, G u := by
  have hmem_iff : ∀ q : SitePair r s N, q ∈ singleSiteFinset K r s N idx₀ ↔
      siteEval q idx₀ ∈ insideBox K N ∧
        ∀ idx ≠ idx₀, siteEval q idx ∈ outsideBox K N := fun q ↦ by
    simp only [mem_singleSiteFinset_iff, insideBox, outsideBox, Finset.mem_filter,
      Finset.mem_univ, true_and]
  let T := ↥(insideBox K N) × ({idx : Fin r ⊕ Fin s // idx ≠ idx₀} → ↥(outsideBox K N))
  let e : ↥(singleSiteFinset K r s N idx₀) ≃ T :=
    { toFun := fun q ↦
        have hq := (hmem_iff q.1).mp q.2
        (⟨siteEval q.1 idx₀, hq.1⟩, fun idx ↦ ⟨siteEval q.1 idx.1, hq.2 idx.1 idx.2⟩)
      invFun := fun p ↦
        let fn : Fin r ⊕ Fin s → PlayerSite N := fun idx ↦
          if h : idx = idx₀ then p.1.1 else (p.2 ⟨idx, h⟩).1
        ⟨(fun i ↦ fn (Sum.inl i), fun j ↦ fn (Sum.inr j)), (hmem_iff _).mpr
          ⟨by rw [siteEval_mk]; simp [fn, p.1.2],
           fun idx hne ↦ by rw [siteEval_mk]; simp [fn, hne, (p.2 ⟨idx, hne⟩).2]⟩⟩
      left_inv := fun q ↦ Subtype.ext (by
        have hfn : ∀ idx, (if h : idx = idx₀ then siteEval q.1 idx₀ else siteEval q.1 idx) =
            siteEval q.1 idx := fun idx ↦ by split_ifs with h <;> simp [h]
        exact Prod.ext (funext fun i ↦ hfn (Sum.inl i)) (funext fun j ↦ hfn (Sum.inr j)))
      right_inv := fun p ↦ Prod.ext (Subtype.ext (by cases idx₀ <;> simp [siteEval]))
        (funext fun idx ↦ Subtype.ext (by
          rcases idx with ⟨i | j, hne⟩ <;> simp [siteEval, hne])) }
  rw [← Finset.sum_coe_sort (singleSiteFinset K r s N idx₀) (fun q ↦ G (siteEval q idx₀)),
    ← Fintype.sum_equiv e.symm (fun p : T ↦ G p.1.1) (fun q ↦ G (siteEval q.1 idx₀))
      (fun p ↦ by cases idx₀ <;> simp [e, siteEval]), Fintype.sum_prod_type]
  dsimp only; simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_coe, card_outsideBox hN, card_subtype_ne idx₀, Fintype.card_sum,
    Fintype.card_fin]
  push_cast; rw [← Finset.mul_sum, Finset.sum_coe_sort (insideBox K N) G, mul_comm]

private theorem one_sub_one_sub_pow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (d : ℕ) :
    0 ≤ 1 - (1 - t) ^ d ∧ 1 - (1 - t) ^ d ≤ (d : ℝ) * t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow0 : 0 ≤ (1 - t) ^ d := pow_nonneg (by linarith) _
    have hpow1 : (1 - t) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; constructor <;> nlinarith

private theorem discGenAPrime_eq_sum_insideBox {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-((K : ℤ) - 2)) ((K : ℤ) - 2)) f)
    (η₀ : PlayerSite N → Bool) : discGenAPrime N (psiN N f) η₀ = ∑ u ∈ insideBox K N,
      ((1 / 2 : ℝ) * psiN N f (transferFin N u false η₀) +
       (1 / 2 : ℝ) * psiN N f (transferFin N u true η₀) - psiN N f η₀) := by
  rw [discGenAPrime_apply, ← Finset.sum_subset (Finset.subset_univ (insideBox K N))]
  intro u _ hu; simp only [insideBox, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
  rw [psiN_eq_of_eq_on_box hN hf fun z hz ↦ transferFin_eq_of_outside hN hu hz false η₀,
    psiN_eq_of_eq_on_box hN hf fun z hz ↦ transferFin_eq_of_outside hN hu hz true η₀]; ring

private theorem discGenB_eq_sum_insideBox (p : Fin 4 → ℝ) {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-((K : ℤ) - 2)) ((K : ℤ) - 2)) f)
    (η₀ : PlayerSite N → Bool) : discGenB p N (psiN N f) η₀ =
      ∑ u ∈ insideBox K N, rateBFin p N u η₀ * (psiN N f (flipAt u η₀) - psiN N f η₀) := by
  rw [discGenB_apply, ← Finset.sum_subset (Finset.subset_univ (insideBox K N))]
  intro u _ hu; simp only [insideBox, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
  rw [psiN_eq_of_eq_on_box hN hf fun z _ ↦ flipAt_of_ne η₀ (by intro h; subst h; omega),
    sub_self, mul_zero]

private theorem card_badBFinset_le {K N r s : ℕ} (hN : 2 * K + 4 ≤ N) (j₀ : Fin s) :
    (singleSiteFinset K r s N (Sum.inr j₀) \ goodBFinset K r s N j₀).card ≤
      (5 * r + 3 * s) * (2 * K + 1) * N ^ (r + s - 2) := by
  let UL := Finset.univ.biUnion fun i : Fin r ↦ Finset.univ.filter fun q : SitePair r s N ↦
    siteEval q (Sum.inr j₀) ∈ insideBox K N ∧
      siteEval q (Sum.inl i) ∈ nbhd5Finset N (siteEval q (Sum.inr j₀))
  let UR := Finset.univ.biUnion fun j : Fin s ↦ if j = j₀ then ∅ else
    Finset.univ.filter fun q : SitePair r s N ↦
      siteEval q (Sum.inr j₀) ∈ insideBox K N ∧
        siteEval q (Sum.inr j) ∈ nbhd3Finset N (siteEval q (Sum.inr j₀))
  have hsub : singleSiteFinset K r s N (Sum.inr j₀) \ goodBFinset K r s N j₀ ⊆ UL ∪ UR := by
    intro q hq; rw [Finset.mem_sdiff] at hq
    have hnot : ¬ ((∀ i, q.1 i ∉ nbhd5Finset N (q.2 j₀)) ∧
        (∀ j ≠ j₀, q.2 j ∉ nbhd3Finset N (q.2 j₀))) :=
      fun hg ↦ hq.2 (Finset.mem_filter.mpr ⟨hq.1, hg⟩)
    rw [not_and_or] at hnot
    have hj0 : siteEval q (Sum.inr j₀) ∈ insideBox K N := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mem_singleSiteFinset_iff.mp hq.1).1⟩
    rcases hnot with hL | hR
    · push Not at hL; obtain ⟨i, hi⟩ := hL
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hi⟩⟩)
    · push Not at hR; obtain ⟨j, hne, hj⟩ := hR
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hj⟩
  have hUL : UL.card ≤ 5 * r * (2 * K + 1) * N ^ (r + s - 2) := by
    refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_card_nsmul _ _
      ((2 * K + 1) * 5 * N ^ (r + s - 2)) fun i _ ↦
        card_dep_siteEval_le hN (by simp) (nbhd5Finset N) (card_nbhd5Finset_le N)) ?_)
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]; exact le_of_eq (by ring)
  have hUR : UR.card ≤ 3 * s * (2 * K + 1) * N ^ (r + s - 2) := by
    refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_card_nsmul _ _
      ((2 * K + 1) * 3 * N ^ (r + s - 2)) fun j _ ↦ ?_) ?_)
    · split_ifs with h
      · simp
      · exact card_dep_siteEval_le hN (fun he ↦ h (Sum.inr.inj he))
          (nbhd3Finset N) (card_nbhd3Finset_le N)
    · simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]; exact le_of_eq (by ring)
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by nlinarith))

private def stepPairSum (p : Fin 4 → ℝ) {r s N : ℕ} (f : (ℤ → Bool) → ℝ)
    (η₀ : PlayerSite N → Bool) (q : SitePair r s N) : ℝ :=
  ∑ a : Fin r → Bool, ∑ b : Fin s → Bool, seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
    (psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) - psiN N f η₀)

private theorem sum_goodBFinset (p : Fin 4 → ℝ) {K r s N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-((K : ℤ) - 2)) ((K : ℤ) - 2)) f)
    (η₀ : PlayerSite N → Bool) (j₀ : Fin s) {q : SitePair r s N}
    (hq : q ∈ goodBFinset K r s N j₀) :
    stepPairSum p f η₀ q = (2 : ℝ) ^ r *
      (rateBFin p N (q.2 j₀) η₀ * (psiN N f (flipAt (q.2 j₀) η₀) - psiN N f η₀)) := by
  rw [goodBFinset, Finset.mem_filter] at hq
  have hoth := (mem_singleSiteFinset_iff.mp hq.1).2
  have hA : ∀ i, K < (q.1 i).1.natAbs := fun i ↦ hoth (Sum.inl i) (by simp)
  have hB : ∀ j ≠ j₀, K < (q.2 j).1.natAbs := fun j hj ↦ hoth (Sum.inr j) (by simp [hj])
  have hinner : ∀ a : Fin r → Bool,
      (∑ b : Fin s → Bool, seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
        (psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) - psiN N f η₀)) =
      rateBFin p N (q.2 j₀) η₀ * (psiN N f (flipAt (q.2 j₀) η₀) - psiN N f η₀) := fun a ↦ by
    have hηA : ∀ w ∈ nbhd3Finset N (q.2 j₀), seqTransferFin N q.1 a η₀ w = η₀ w :=
      fun w hw ↦ seqTransferFin_eq_of_forall (by omega : 3 ≤ N)
        (fun i ↦ notMem_nbhd5Finset (hq.2.1 i) w hw) a η₀
    have hterm : ∀ b : Fin s → Bool,
        seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
          (psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) - psiN N f η₀) =
        (if b j₀ then seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) else 0) *
          (psiN N f (flipAt (q.2 j₀) η₀) - psiN N f η₀) := fun b ↦ by
      by_cases hb : b j₀ = true
      · have hpsi : psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) =
            psiN N f (flipAt (q.2 j₀) η₀) := psiN_eq_of_eq_on_box hN hf fun z hz ↦ by
          rw [seqFlipFin_eq_single_of_outside hb (fun j hj ↦ Or.inr (hB j hj)) _ (by omega),
            flipAt_apply, flipAt_apply]
          split_ifs
          · rw [hηA (q.2 j₀) (by simp)]
          · rw [seqTransferFin_eq_of_outside hN hA a η₀ hz]
        simp only [hb, ↓reduceIte, hpsi]
      · have hbf : b j₀ = false := Bool.eq_false_iff.mpr hb
        have hpsi : psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) = psiN N f η₀ :=
          psiN_eq_of_eq_on_box hN hf fun z hz ↦ by
            rw [seqFlipFin_eq_of_outside (fun j ↦ if hj : j = j₀ then Or.inl (hj ▸ hbf)
              else Or.inr (hB j hj)) _ (by omega), seqTransferFin_eq_of_outside hN hA a η₀ hz]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hpsi, sub_self, mul_zero, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul,
      sum_seqFlipWeight_filter_eq_rateBFin p N j₀ q.2 _ η₀ hηA hq.2.2]
  simp_rw [stepPairSum, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl

private theorem sum_singleAFinset (p : Fin 4 → ℝ) {K r s N : ℕ} (hr : 1 ≤ r) (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-((K : ℤ) - 2)) ((K : ℤ) - 2)) f)
    (η₀ : PlayerSite N → Bool) (i₀ : Fin r) :
    (∑ q ∈ singleSiteFinset K r s N (Sum.inl i₀), stepPairSum p f η₀ q) =
      (2 : ℝ) ^ r * ((N - (2 * K + 1) : ℕ) : ℝ) ^ (r + s - 1) *
        discGenAPrime N (psiN N f) η₀ := by
  have hterm : ∀ q ∈ singleSiteFinset K r s N (Sum.inl i₀), stepPairSum p f η₀ q =
      (2 : ℝ) ^ (r - 1) * ((psiN N f (transferFin N (q.1 i₀) false η₀) - psiN N f η₀) +
        (psiN N f (transferFin N (q.1 i₀) true η₀) - psiN N f η₀)) := fun q hq ↦ by
    have hoth := (mem_singleSiteFinset_iff.mp hq).2
    have hA : ∀ i ≠ i₀, K < (q.1 i).1.natAbs := fun i hi ↦ hoth (Sum.inl i) (by simp [hi])
    have hB : ∀ j, K < (q.2 j).1.natAbs := fun j ↦ hoth (Sum.inr j) (by simp)
    have hinner : ∀ a : Fin r → Bool,
        (∑ b : Fin s → Bool, seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
          (psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) - psiN N f η₀)) =
        psiN N f (transferFin N (q.1 i₀) (a i₀) η₀) - psiN N f η₀ := fun a ↦ by
      have hconst : ∀ b : Fin s → Bool,
          psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) =
          psiN N f (transferFin N (q.1 i₀) (a i₀) η₀) := fun _ ↦
        psiN_eq_of_eq_on_box hN hf fun z hz ↦ by
          rw [seqFlipFin_eq_of_outside (fun j ↦ Or.inr (hB j)) _ (by omega),
            seqTransferFin_eq_single_of_outside hN hA a η₀ hz]
      simp_rw [hconst, ← Finset.sum_mul, seqFlipWeight_sum_eq_one, one_mul]
    simp_rw [stepPairSum, hinner]
    rw [← Fintype.sum_equiv (piAtEquiv i₀ Bool).symm
      (fun u ↦ psiN N f (transferFin N (q.1 i₀) u.1 η₀) - psiN N f η₀)
      (fun a ↦ psiN N f (transferFin N (q.1 i₀) (a i₀) η₀) - psiN N f η₀)
      (fun u ↦ by simp [piAtEquiv]), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_subtype_ne i₀,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool]
    push_cast; ring
  have hsum_ev := singleSite_sum_eval (s := s) hN (Sum.inl i₀) (fun u ↦
    (psiN N f (transferFin N u false η₀) - psiN N f η₀) +
      (psiN N f (transferFin N u true η₀) - psiN N f η₀))
  dsimp only [siteEval, Sum.elim_inl] at hsum_ev
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_ev, discGenAPrime_eq_sum_insideBox hN hf]
  have h2r : (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ r := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [hm, Nat.succ_sub_one, pow_succ]
  rw [← h2r, mul_assoc ((2 : ℝ) ^ (r - 1)) 2, mul_assoc ((2 : ℝ) ^ (r - 1)), Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring

private theorem sum_stepPairSum (p : Fin 4 → ℝ) (r s N : ℕ) (f : (ℤ → Bool) → ℝ)
    (η₀ : PlayerSite N → Bool) :
    (∑ a : Fin r → Bool, ∑ b : Fin s → Bool, ∑ x : Fin r → PlayerSite N,
        ∑ y : Fin s → PlayerSite N, seqFlipWeight p N y b (seqTransferFin N x a η₀) *
          (psiN N f (seqFlipFin N y b (seqTransferFin N x a η₀)) - psiN N f η₀)) =
      ∑ q : SitePair r s N, stepPairSum p f η₀ q := by
  rw [Fintype.sum_prod_type]; simp_rw [stepPairSum]
  conv_lhs => arg 2; intro a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  conv_lhs => arg 2; intro a; rw [Finset.sum_comm]
  exact Finset.sum_comm

private theorem abs_stepPairSum_le (p : Fin 4 → ℝ) (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    {r s N : ℕ} {f : (ℤ → Bool) → ℝ} {Mf : ℝ}
    (hdiff : ∀ η₁ η₂, |psiN N f η₁ - psiN N f η₂| ≤ 2 * Mf)
    (η₀ : PlayerSite N → Bool) (q : SitePair r s N) :
    |stepPairSum p f η₀ q| ≤ (2 : ℝ) ^ r * (2 * Mf) := by
  have ha : ∀ a : Fin r → Bool, |∑ b : Fin s → Bool,
      seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
        (psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) - psiN N f η₀)| ≤ 2 * Mf :=
    fun a ↦ calc |∑ b : Fin s → Bool, _|
        ≤ ∑ b : Fin s → Bool,
            |seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
              (psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) - psiN N f η₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin s → Bool,
            seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) * (2 * Mf) :=
          Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul, abs_of_nonneg (seqFlipWeight_nonneg hp N _ _ _)]
            exact mul_le_mul_of_nonneg_left (hdiff _ _) (seqFlipWeight_nonneg hp N _ _ _)
      _ = 2 * Mf := by rw [← Finset.sum_mul, seqFlipWeight_sum_eq_one, one_mul]
  calc |stepPairSum p f η₀ q|
      ≤ ∑ a : Fin r → Bool, |∑ b : Fin s → Bool,
          seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
            (psiN N f (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) - psiN N f η₀)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin r → Bool, (2 * Mf) := Finset.sum_le_sum fun a _ ↦ ha a
    _ = (2 : ℝ) ^ r * (2 * Mf) := by
        simp [Finset.sum_const, Fintype.card_bool, nsmul_eq_mul]

/-- Uniform $O(N^{-1})$ generator approximation: for $p_m \in [0, 1]$, $r, s \ge 1$, $K \ge 2$,
and $f$ supported on $[-(K - 2), K - 2]$, with $\gamma := r / (r + s)$, there exists
$C \in \mathbb{R}$ such that for all $N \ge 2K + 4$ and $\eta \in \Sigma_N$,
$|(\Omega^N_{[r, s]'} \psi_N f)(\eta) - \psi_N(\Omega_{C'} f)(\eta)| \le C / N$. -/
theorem discGenPeriodic_psiN_eq_infGenCPrime_add_error (p : Fin 4 → ℝ)
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s K : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hK : 2 ≤ K)
    {f : (ℤ → Bool) → ℝ}
    (hf : HasCylinderSupport (Finset.Icc (-((K : ℤ) - 2)) ((K : ℤ) - 2)) f) :
    ∃ C : ℝ, ∀ N ≥ 2 * K + 4, ∀ η : PlayerSite N → Bool,
      |discGenPeriodic p r s N (psiN N f) η -
        psiN N (infGenCPrime p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) (K + 1) f) η| ≤ C / (N : ℝ) := by
  have hfK : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f :=
    hf.mono (Finset.Icc_subset_Icc (by omega) (by omega))
  obtain ⟨Mf, hMf0, hMf⟩ := hf.exists_abs_le
  let C : ℝ := ((r : ℝ) + (s : ℝ) - 1) * (2 * (K : ℝ) + 1) ^ 2 * (2 * Mf) +
    ((5 * (r : ℝ) + 3 * (s : ℝ)) * (2 * (K : ℝ) + 1) * (4 * Mf) +
      ((r : ℝ) + (s : ℝ)) * (2 * (K : ℝ) + 1) ^ 2 * (2 * Mf))
  refine ⟨C, fun N hN η₀ ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrs : 1 ≤ r + s := by omega
  have hrs_pos : (0 : ℝ) < (r : ℝ) + (s : ℝ) := by exact_mod_cast (by omega : 0 < r + s)
  have hrs1 : (0 : ℝ) ≤ (r : ℝ) + (s : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hrs)
  have hdiff : ∀ η₁ η₂, |psiN N f η₁ - psiN N f η₂| ≤ 2 * Mf := fun η₁ η₂ ↦ by
    rw [psiN_apply, psiN_apply]
    exact le_trans (abs_sub _ _) (by linarith [hMf (embedConfig N η₁), hMf (embedConfig N η₂)])
  rw [← discGenCPrime_psiN p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hN hfK η₀, discGenCPrime_apply,
    show 1 - (r : ℝ) / ((r : ℝ) + (s : ℝ)) = (s : ℝ) / ((r : ℝ) + (s : ℝ)) by field_simp; ring,
    discGenPeriodic_expansion p hrs (by omega : 1 ≤ N) (psiN N f) η₀, sum_stepPairSum]
  let g := stepPairSum (r := r) (s := s) p f η₀
  have hg_bnd : ∀ q : SitePair r s N, |g q| ≤ (2 : ℝ) ^ r * (2 * Mf) :=
    abs_stepPairSum_le p hp hdiff η₀
  have hzero : (∑ q ∈ Finset.univ.filter (fun q : SitePair r s N ↦ (smallSet K q).card = 0),
      g q) = 0 :=
    Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      have hsc0 : (smallSet K q).card = 0 := (Finset.mem_filter.mp hq).2
      have hne : ∀ idx, K < (siteEval q idx).1.natAbs := fun idx ↦ by
        by_contra hle; exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ idx, Nat.le_of_not_lt hle⟩) hsc0
      rw [psiN_eq_of_eq_on_box hN hf fun z hz ↦ by
        rw [seqFlipFin_eq_of_outside (y := q.2) (fun j ↦ Or.inr (hne (Sum.inr j))) _ (by omega),
          seqTransferFin_eq_of_outside hN (x := q.1) (fun i ↦ hne (Sum.inl i)) _ _ hz],
        sub_self, mul_zero]
  have h1A : (∑ i₀ : Fin r, ∑ q ∈ singleSiteFinset K r s N (Sum.inl i₀), g q) =
      (r : ℝ) * (2 : ℝ) ^ r * ((N - (2 * K + 1) : ℕ) : ℝ) ^ (r + s - 1) *
        discGenAPrime N (psiN N f) η₀ := by
    simp_rw [g, sum_singleAFinset p hr hN hf η₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  let badB : Fin s → Finset (SitePair r s N) := fun j₀ ↦
    singleSiteFinset K r s N (Sum.inr j₀) \ goodBFinset K r s N j₀
  let F : PlayerSite N → ℝ := fun u ↦ rateBFin p N u η₀ * (psiN N f (flipAt u η₀) - psiN N f η₀)
  have hF_bnd : ∀ u, |F u| ≤ 2 * Mf := fun u ↦ by
    have hrB := rateBFin_mem_Icc hp N u η₀; rw [abs_mul, abs_of_nonneg hrB.1]
    exact le_trans (mul_le_mul hrB.2 (hdiff _ _) (abs_nonneg _) (by linarith)) (by linarith)
  let errB : Fin s → ℝ := fun j₀ ↦ ∑ q ∈ badB j₀, (g q - (2 : ℝ) ^ r * F (q.2 j₀))
  have herrB_bnd : ∀ j₀ : Fin s, |errB j₀| ≤ ((5 * (r : ℝ) + 3 * (s : ℝ)) *
      (2 * (K : ℝ) + 1) * (4 * Mf)) * (2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2) := fun j₀ ↦ by
    have hcR : ((badB j₀).card : ℝ) ≤
        ((5 * (r : ℝ) + 3 * (s : ℝ)) * (2 * (K : ℝ) + 1)) * (N : ℝ) ^ (r + s - 2) := by
      exact_mod_cast card_badBFinset_le hN j₀
    calc |errB j₀| ≤ ∑ q ∈ badB j₀, |g q - (2 : ℝ) ^ r * F (q.2 j₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ badB j₀, ((2 : ℝ) ^ r * (4 * Mf)) := Finset.sum_le_sum fun q _ ↦ by
          have h2 : |(2 : ℝ) ^ r * F (q.2 j₀)| ≤ (2 : ℝ) ^ r * (2 * Mf) := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hF_bnd _) (by positivity)
          exact le_trans (abs_sub _ _) (by linarith [hg_bnd q, h2])
      _ = ((badB j₀).card : ℝ) * ((2 : ℝ) ^ r * (4 * Mf)) := by simp
      _ ≤ (((5 * (r : ℝ) + 3 * (s : ℝ)) * (2 * (K : ℝ) + 1)) * (N : ℝ) ^ (r + s - 2)) *
            ((2 : ℝ) ^ r * (4 * Mf)) := mul_le_mul_of_nonneg_right hcR (by positivity)
      _ = ((5 * (r : ℝ) + 3 * (s : ℝ)) * (2 * (K : ℝ) + 1) * (4 * Mf)) *
            (2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2) := by ring
  have h1B : (∑ j₀ : Fin s, ∑ q ∈ singleSiteFinset K r s N (Sum.inr j₀), g q) =
      (s : ℝ) * (2 : ℝ) ^ r * ((N - (2 * K + 1) : ℕ) : ℝ) ^ (r + s - 1) *
        discGenB p N (psiN N f) η₀ + ∑ j₀ : Fin s, errB j₀ := by
    have hj : ∀ j₀ : Fin s, (∑ q ∈ singleSiteFinset K r s N (Sum.inr j₀), g q) =
        (2 : ℝ) ^ r * ((N - (2 * K + 1) : ℕ) : ℝ) ^ (r + s - 1) *
          discGenB p N (psiN N f) η₀ + errB j₀ := fun j₀ ↦ by
      have hsub : goodBFinset K r s N j₀ ⊆ singleSiteFinset K r s N (Sum.inr j₀) :=
        Finset.filter_subset _ _
      have hsum_ev := singleSite_sum_eval (r := r) (s := s) hN (Sum.inr j₀) F
      dsimp only [siteEval, Sum.elim_inr] at hsum_ev
      rw [← Finset.sum_sdiff hsub]
      dsimp only [g]
      rw [Finset.sum_congr rfl (fun q hq ↦ sum_goodBFinset p hN hf η₀ j₀ hq),
        show (∑ q ∈ goodBFinset K r s N j₀, (2 : ℝ) ^ r * F (q.2 j₀)) =
          (∑ q ∈ singleSiteFinset K r s N (Sum.inr j₀), (2 : ℝ) ^ r * F (q.2 j₀)) -
            ∑ q ∈ badB j₀, (2 : ℝ) ^ r * F (q.2 j₀) by
              dsimp [badB]; rw [← Finset.sum_sdiff hsub]; ring,
        ← Finset.mul_sum, hsum_ev, ← discGenB_eq_sum_insideBox p hN hf]
      dsimp [errB, badB]; rw [Finset.sum_sub_distrib]; ring
    simp_rw [hj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring_nf
  let W : ℝ := 1 / (((r : ℝ) + (s : ℝ)) * (2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 1))
  have hW_pos : 0 ≤ W := by dsimp [W]; positivity
  rw [sum_split_smallCount K r s N g, hzero, zero_add, h1A, h1B]
  let qPow : ℝ := (((N - (2 * K + 1) : ℕ) : ℝ) / (N : ℝ)) ^ (r + s - 1)
  have hqPow_eq : (((N - (2 * K + 1) : ℕ) : ℝ) / (N : ℝ)) = 1 - (2 * K + 1 : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 * K + 1 ≤ N)]; push_cast; field_simp
  have hber := one_sub_one_sub_pow_le (t := (2 * K + 1 : ℝ) / (N : ℝ)) (by positivity)
    (by rw [div_le_one hNpos]; exact_mod_cast (by omega : 2 * K + 1 ≤ N)) (r + s - 1)
  rw [← hqPow_eq] at hber
  have hqPow_abs : |qPow - 1| ≤ (((r : ℝ) + (s : ℝ) - 1) * (2 * (K : ℝ) + 1)) / (N : ℝ) := by
    rw [show qPow - 1 = -(1 - qPow) by ring, abs_neg, abs_of_nonneg hber.1]
    calc 1 - qPow ≤ ((r + s - 1 : ℕ) : ℝ) * ((2 * K + 1 : ℝ) / (N : ℝ)) := hber.2
      _ = _ := by rw [Nat.cast_sub hrs, Nat.cast_add]; ring
  have hdiscA_bnd : |discGenAPrime N (psiN N f) η₀| ≤ (2 * (K : ℝ) + 1) * (2 * Mf) := by
    rw [discGenAPrime_eq_sum_insideBox hN hf]
    calc |∑ u ∈ insideBox K N, ((1 / 2 : ℝ) * psiN N f (transferFin N u false η₀) +
            (1 / 2 : ℝ) * psiN N f (transferFin N u true η₀) - psiN N f η₀)|
        ≤ ∑ u ∈ insideBox K N, |(1 / 2 : ℝ) * psiN N f (transferFin N u false η₀) +
            (1 / 2 : ℝ) * psiN N f (transferFin N u true η₀) - psiN N f η₀| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ insideBox K N, (2 * Mf) := Finset.sum_le_sum fun u _ ↦ by
          rw [show (1 / 2 : ℝ) * psiN N f (transferFin N u false η₀) +
              (1 / 2 : ℝ) * psiN N f (transferFin N u true η₀) - psiN N f η₀ =
              (1 / 2 : ℝ) * (psiN N f (transferFin N u false η₀) - psiN N f η₀) +
              (1 / 2 : ℝ) * (psiN N f (transferFin N u true η₀) - psiN N f η₀) by ring]
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [hdiff (transferFin N u false η₀) η₀, hdiff (transferFin N u true η₀) η₀]
      _ = (2 * (K : ℝ) + 1) * (2 * Mf) := by
          rw [Finset.sum_const, card_insideBox hN, nsmul_eq_mul]; push_cast; rfl
  have hdiscB_bnd : |discGenB p N (psiN N f) η₀| ≤ (2 * (K : ℝ) + 1) * (2 * Mf) := by
    rw [discGenB_eq_sum_insideBox p hN hf]
    calc |∑ u ∈ insideBox K N, F u| ≤ ∑ u ∈ insideBox K N, |F u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ insideBox K N, (2 * Mf) := Finset.sum_le_sum fun u _ ↦ hF_bnd u
      _ = (2 * (K : ℝ) + 1) * (2 * Mf) := by
          rw [Finset.sum_const, card_insideBox hN, nsmul_eq_mul]; push_cast; rfl
  have hWN : W * ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2)) = 1 / (((r : ℝ) + (s : ℝ)) * (N : ℝ)) := by
    dsimp [W]; rw [show (N : ℝ) ^ (r + s - 1) = (N : ℝ) ^ (r + s - 2) * (N : ℝ) from by
      rw [show r + s - 1 = (r + s - 2) + 1 by omega, pow_succ]]; field_simp
  have herrB_tot : |W * ∑ j₀ : Fin s, errB j₀| ≤
      ((5 * (r : ℝ) + 3 * (s : ℝ)) * (2 * (K : ℝ) + 1) * (4 * Mf)) / (N : ℝ) := by
    let B := (5 * (r : ℝ) + 3 * (s : ℝ)) * (2 * (K : ℝ) + 1) * (4 * Mf)
    have hsum : |∑ j₀ : Fin s, errB j₀| ≤ (s : ℝ) * B * ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2)) :=
      calc |∑ j₀ : Fin s, errB j₀| ≤ ∑ j₀ : Fin s, |errB j₀| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j₀ : Fin s, (B * (2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2)) :=
            Finset.sum_le_sum fun j₀ _ ↦ herrB_bnd j₀
        _ = (s : ℝ) * B * ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [abs_mul, abs_of_nonneg hW_pos]
    calc W * |∑ j₀ : Fin s, errB j₀|
        ≤ W * ((s : ℝ) * B * ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2))) :=
          mul_le_mul_of_nonneg_left hsum hW_pos
      _ = ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * (B / (N : ℝ)) := by
          rw [show W * ((s : ℝ) * B * ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2))) =
            (s : ℝ) * B * (W * ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2))) by ring, hWN]; field_simp
      _ ≤ 1 * (B / (N : ℝ)) := mul_le_mul_of_nonneg_right
          (by rw [div_le_one hrs_pos]; linarith) (by positivity)
      _ = B / (N : ℝ) := one_mul _
  have herr2_tot :
      |W * ∑ q ∈ Finset.univ.filter (fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card), g q| ≤
      (((r : ℝ) + (s : ℝ)) * (2 * (K : ℝ) + 1) ^ 2 * (2 * Mf)) / (N : ℝ) := by
    have hc2 : ((Finset.univ.filter fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card).card : ℝ) ≤
        ((r : ℝ) + (s : ℝ)) ^ 2 * (2 * (K : ℝ) + 1) ^ 2 * (N : ℝ) ^ (r + s - 2) := by
      exact_mod_cast card_twoOrMore_le (r := r) (s := s) hN
    have hsum2 :
        |∑ q ∈ Finset.univ.filter (fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card), g q| ≤
        ((r : ℝ) + (s : ℝ)) ^ 2 * (2 * (K : ℝ) + 1) ^ 2 * (2 * Mf) *
          ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2)) :=
      calc |∑ q ∈ Finset.univ.filter (fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card), g q|
          ≤ ∑ q ∈ Finset.univ.filter (fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card), |g q| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card),
              ((2 : ℝ) ^ r * (2 * Mf)) := Finset.sum_le_sum fun q _ ↦ hg_bnd q
        _ = ((Finset.univ.filter fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card).card : ℝ) *
              ((2 : ℝ) ^ r * (2 * Mf)) := by simp
        _ ≤ (((r : ℝ) + (s : ℝ)) ^ 2 * (2 * (K : ℝ) + 1) ^ 2 * (N : ℝ) ^ (r + s - 2)) *
              ((2 : ℝ) ^ r * (2 * Mf)) := mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = _ := by ring
    rw [abs_mul, abs_of_nonneg hW_pos]
    calc W * |∑ q ∈ Finset.univ.filter (fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card), g q|
        ≤ W * (((r : ℝ) + (s : ℝ)) ^ 2 * (2 * (K : ℝ) + 1) ^ 2 * (2 * Mf) *
            ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2))) := mul_le_mul_of_nonneg_left hsum2 hW_pos
      _ = (((r : ℝ) + (s : ℝ)) ^ 2 * (2 * (K : ℝ) + 1) ^ 2 * (2 * Mf)) *
            (W * ((2 : ℝ) ^ r * (N : ℝ) ^ (r + s - 2))) := by ring
      _ = _ := by rw [hWN]; field_simp
  have h1AB_err : |((r : ℝ) / ((r : ℝ) + (s : ℝ))) * (qPow - 1) *
      discGenAPrime N (psiN N f) η₀ + ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * (qPow - 1) *
      discGenB p N (psiN N f) η₀| ≤
      (((r : ℝ) + (s : ℝ) - 1) * (2 * (K : ℝ) + 1) ^ 2 * (2 * Mf)) / (N : ℝ) := by
    let α := (r : ℝ) / ((r : ℝ) + (s : ℝ))
    let β := (s : ℝ) / ((r : ℝ) + (s : ℝ))
    have hα : 0 ≤ α := by dsimp [α]; positivity
    have hβ : 0 ≤ β := by dsimp [β]; positivity
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp
    have hnn : 0 ≤ (((r : ℝ) + (s : ℝ) - 1) * (2 * (K : ℝ) + 1)) / (N : ℝ) :=
      div_nonneg (mul_nonneg hrs1 (by positivity)) hNpos.le
    calc |α * (qPow - 1) * discGenAPrime N (psiN N f) η₀ +
          β * (qPow - 1) * discGenB p N (psiN N f) η₀|
        ≤ α * |qPow - 1| * |discGenAPrime N (psiN N f) η₀| +
          β * |qPow - 1| * |discGenB p N (psiN N f) η₀| := by
            refine le_trans (abs_add_le _ _) ?_
            simp only [abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]; exact le_rfl
      _ ≤ α * ((((r : ℝ) + (s : ℝ) - 1) * (2 * (K : ℝ) + 1) / (N : ℝ)) *
            ((2 * (K : ℝ) + 1) * (2 * Mf))) +
          β * ((((r : ℝ) + (s : ℝ) - 1) * (2 * (K : ℝ) + 1) / (N : ℝ)) *
            ((2 * (K : ℝ) + 1) * (2 * Mf))) := by
            refine add_le_add ?_ ?_ <;> rw [mul_assoc]
            · exact mul_le_mul_of_nonneg_left
                (mul_le_mul hqPow_abs hdiscA_bnd (abs_nonneg _) hnn) hα
            · exact mul_le_mul_of_nonneg_left
                (mul_le_mul hqPow_abs hdiscB_bnd (abs_nonneg _) hnn) hβ
      _ = _ := by rw [← add_mul, hαβ, one_mul]; ring
  have hrew : W * ((r : ℝ) * (2 : ℝ) ^ r * ((N - (2 * K + 1) : ℕ) : ℝ) ^ (r + s - 1) *
        discGenAPrime N (psiN N f) η₀ + ((s : ℝ) * (2 : ℝ) ^ r *
        ((N - (2 * K + 1) : ℕ) : ℝ) ^ (r + s - 1) * discGenB p N (psiN N f) η₀ +
        ∑ j₀ : Fin s, errB j₀) + ∑ q ∈ Finset.univ.filter (fun q : SitePair r s N ↦
        2 ≤ (smallSet K q).card), g q) -
      (((r : ℝ) / ((r : ℝ) + (s : ℝ))) * discGenAPrime N (psiN N f) η₀ +
       ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * discGenB p N (psiN N f) η₀) =
      (((r : ℝ) / ((r : ℝ) + (s : ℝ))) * (qPow - 1) * discGenAPrime N (psiN N f) η₀ +
       ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * (qPow - 1) * discGenB p N (psiN N f) η₀) +
      (W * ∑ j₀ : Fin s, errB j₀ + W * ∑ q ∈ Finset.univ.filter
        (fun q : SitePair r s N ↦ 2 ≤ (smallSet K q).card), g q) := by
    have hWA : W * ((r : ℝ) * (2 : ℝ) ^ r * ((N - (2 * K + 1) : ℕ) : ℝ) ^ (r + s - 1) *
        discGenAPrime N (psiN N f) η₀) =
        ((r : ℝ) / ((r : ℝ) + (s : ℝ))) * qPow * discGenAPrime N (psiN N f) η₀ := by
      dsimp [W, qPow]; rw [div_pow]; field_simp
    have hWB : W * ((s : ℝ) * (2 : ℝ) ^ r * ((N - (2 * K + 1) : ℕ) : ℝ) ^ (r + s - 1) *
        discGenB p N (psiN N f) η₀) =
        ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * qPow * discGenB p N (psiN N f) η₀ := by
      dsimp [W, qPow]; rw [div_pow]; field_simp
    rw [mul_add, mul_add, mul_add, hWA, hWB]; ring
  change |W * _ - _| ≤ C / (N : ℝ); rw [hrew]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add h1AB_err (abs_add_le _ _))
    (le_trans (add_le_add le_rfl (add_le_add herrB_tot herr2_tot)) ?_))
  dsimp [C]; ring_nf; exact le_rfl

/-- General-radius periodic generator approximation for any cylinder observable $f$ supported on
$[-L, L]$ ($L \in \mathbb{N}$), taking $r, s \ge 1$ and $N \ge 2(L + 2) + 4$. -/
theorem exists_const_abs_discGenPeriodic_psiN_sub_le_of_support (p : Fin 4 → ℝ)
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s L : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(L : ℤ)) (L : ℤ)) f) :
    ∃ C : ℝ, ∀ N ≥ 2 * (L + 2) + 4, ∀ η : PlayerSite N → Bool,
      |discGenPeriodic p r s N (psiN N f) η -
        psiN N (infGenCPrime p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) (L + 1) f) η| ≤ C / (N : ℝ) := by
  have hIcc : Finset.Icc (-(((L + 2 : ℕ) : ℤ) - 2)) (((L + 2 : ℕ) : ℤ) - 2) =
      Finset.Icc (-(L : ℤ)) (L : ℤ) := by ext z; simp only [Finset.mem_Icc]; omega
  obtain ⟨C, hC⟩ := discGenPeriodic_psiN_eq_infGenCPrime_add_error p hp hr hs
    (by omega : 2 ≤ L + 2) (hIcc ▸ hf)
  refine ⟨C, fun N hN η ↦ ?_⟩
  have hmono : psiN N (infGenCPrime p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) (L + 1) f) η =
      psiN N (infGenCPrime p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) ((L + 2) + 1) f) η := by
    rw [psiN_apply, psiN_apply, infGenCPrime_apply_eq_of_ge p ((r : ℝ) / ((r : ℝ) + (s : ℝ)))
      (by omega : L + 1 ≤ (L + 2) + 1) hf (embedConfig N η)]
  rw [hmono]; exact hC N hN η

end PeriodicGeneratorApproximation
end
end Papers.arxiv_2101_01778
