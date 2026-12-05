module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyna Hulett, Shubham Chandak, Mary
   Wootters, "On Coding for an Abstracted Nanopore Channel for DNA Storage", arXiv:2102.01839
   (v1), https://arxiv.org/abs/2102.01839. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01839.ComputeCapacity
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 3: Algorithm 1 and Theorem 2 (`arXiv:2102.01839v1`)

This module formalizes Algorithm 1 (`writeup.tex:138-156`, `\label{alg:Rf}`) and Theorem 2
(`writeup.tex:158-172`) of *On Coding for an Abstracted Nanopore Channel for DNA Storage*
(`arXiv:2102.01839v1`):

* **Generating series & radius of convergence** (`generatingSeries`, `smallestPosSingularity`,
  `smallestPosSingularity_eq`, `tendsto_readoutCount_rpow_inv_smallestPosSingularity`).
* **Re-indexed subset-construction DFA** (`nanoporeDFAStateEquiv`, `nanoporeDFAFin`): transports
  `nanoporeDFA f` onto `Fin (2 ^ (4 ^ (k - 1)))` with start state `0` and proves that it accepts
  the exact same language and string counts `N_m = readoutCount f m`.
* **Rational generating function from the transfer matrix** (`algorithm1TransferMatrix`,
  `transferCharMatrix`, `transferMinorPoly`, `algorithm1RawDenomPoly`, `algorithm1RawMinorPoly`,
  `algorithm1NumPoly`): builds the polynomial numerator and denominator of
  $$g_f(z) = (-1)^{2^{|Q|}} \frac{\det(I - zT : 2^{|Q|}, 0)}{z \det(I - zT)},$$
  cancels the factor `X` from the minor determinant, and reduces to coprime polynomials
  `algorithm1ReducedNum f` and `algorithm1ReducedDenom f` by dividing by their `gcd`.
* **Algorithm 1 root & output** (`algorithm1Root`, `algorithm1Output`): computes the smallest
  positive real root `r` of `algorithm1ReducedDenom f` and returns `log₂ (1 / r)`.
* **Theorem 2** (`algorithm1Root_eq_inv_two_rpow_capacity`,
  `algorithm1Root_eq_smallestPosSingularity`, `algorithm1Output_eq_capacity`,
  `tendsto_dfaAcceptedCount_nanoporeDFA_algorithm1Output`): proves via the formal power series
  identity in `PowerSeries ℝ` and analytic continuation on `[0, 2^{-C_f})` that
  `algorithm1Root f = 2^{-C_f}` and `algorithm1Output f = capacity f`.
* **Concrete non-vacuity checks** (`algorithm1Output_constMap_one`,
  `algorithm1Output_halfBaseMap_one`).
-/

public section

namespace Papers.arxiv_2102_01839

open Filter Topology Finset Matrix

/-! ## 1. Generating Series and Radius of Convergence (`writeup.tex:124, 134, 166`) -/

/-- The generating series `g_f(z) = ∑_{m=0}^∞ N_m z^m` for the number `N_m = readoutCount f m` of
achievable current readouts of length `m` (`writeup.tex:124, 134`). -/
noncomputable def generatingSeries {k b : ℕ} (f : KMer k → Fin b) (z : ℝ) : ℝ :=
  ∑' m : ℕ, (readoutCount f m : ℝ) * z ^ m

theorem generatingSeries_def {k b : ℕ} (f : KMer k → Fin b) (z : ℝ) :
    generatingSeries f z = ∑' m : ℕ, (readoutCount f m : ℝ) * z ^ m := by
  rfl

/-- The smallest positive singularity `r` (radius of convergence) of the generating series
`g_f(z) = ∑_{m=0}^∞ N_m z^m` (`writeup.tex:136, 153, 166`). -/
noncomputable def smallestPosSingularity {k b : ℕ} (f : KMer k → Fin b) : ℝ :=
  sInf { z : ℝ | 0 < z ∧ ¬ Summable (fun m : ℕ => (readoutCount f m : ℝ) * z ^ m) }

/-- For `z ≥ 2^{-C_f}`, the generating series `∑_m N_m z^m` diverges (`writeup.tex:166`): by
Fekete's inequality `N_m ≥ (2^{C_f})^m`, every term satisfies `N_m z^m ≥ 1`. -/
theorem not_summable_readoutCount_mul_pow_of_inv_le {k b : ℕ} (f : KMer k → Fin b)
    {z : ℝ} (hz : ((2 : ℝ) ^ capacity f)⁻¹ ≤ z) :
    ¬ Summable (fun m : ℕ => (readoutCount f m : ℝ) * z ^ m) := by
  intro hsum
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ capacity f := Real.rpow_pos_of_pos (by norm_num) _
  have hterm : ∀ m : ℕ, (1 : ℝ) ≤ (readoutCount f m : ℝ) * z ^ m := by
    intro m
    have h1 : ((2 : ℝ) ^ capacity f) ^ m ≤ (readoutCount f m : ℝ) :=
      two_rpow_capacity_pow_le_readoutCount f m
    have h2 : (((2 : ℝ) ^ capacity f)⁻¹) ^ m ≤ z ^ m :=
      pow_le_pow_left₀ (inv_nonneg.mpr hc_pos.le) hz m
    calc (1 : ℝ)
        = ((2 : ℝ) ^ capacity f * ((2 : ℝ) ^ capacity f)⁻¹) ^ m := by
          rw [mul_inv_cancel₀ hc_pos.ne', one_pow]
      _ = ((2 : ℝ) ^ capacity f) ^ m * (((2 : ℝ) ^ capacity f)⁻¹) ^ m :=
          mul_pow _ _ _
      _ ≤ (readoutCount f m : ℝ) * z ^ m :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  have hzero : Tendsto (fun m : ℕ => (readoutCount f m : ℝ) * z ^ m) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hle : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hzero (Eventually.of_forall hterm)
  linarith

/-- For `0 ≤ z < 2^{-C_f}`, the generating series `∑_m N_m z^m` converges (`writeup.tex:166`), by
comparison with a convergent geometric series via `lim_{m → ∞} N_m^{1/m} = 2^{C_f}`. -/
theorem summable_readoutCount_mul_pow_of_lt_inv {k b : ℕ} (f : KMer k → Fin b)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz : z < ((2 : ℝ) ^ capacity f)⁻¹) :
    Summable (fun m : ℕ => (readoutCount f m : ℝ) * z ^ m) := by
  let c : ℝ := (2 : ℝ) ^ capacity f
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hcz_lt : c * z < 1 := by
    calc c * z < c * c⁻¹ := mul_lt_mul_of_pos_left hz hc_pos
      _ = 1 := mul_inv_cancel₀ hc_pos.ne'
  let q : ℝ := (c * z + 1) / 2
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := by
    dsimp [q]
    linarith
  have hcz_q : c * z < q := by
    dsimp [q]
    linarith
  have hlim : Tendsto (fun m : ℕ => (readoutCount f m : ℝ) ^ ((m : ℝ)⁻¹) * z)
      atTop (𝓝 (c * z)) :=
    (tendsto_readoutCount_rpow_inv f).mul_const z
  have hev : ∀ᶠ m : ℕ in atTop, (readoutCount f m : ℝ) ^ ((m : ℝ)⁻¹) * z < q :=
    hlim.eventually (gt_mem_nhds hcz_q)
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hq₀ hq₁) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
  have hcnt_pos : (0 : ℝ) < (readoutCount f m : ℝ) := by
    exact_mod_cast readoutCount_pos f m
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnonneg : 0 ≤ (readoutCount f m : ℝ) * z ^ m := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hpow : ((readoutCount f m : ℝ) ^ ((m : ℝ)⁻¹) * z) ^ m ≤ q ^ m :=
    pow_le_pow_left₀ (by positivity) hm.le m
  have hrpow : ((readoutCount f m : ℝ) ^ ((m : ℝ)⁻¹)) ^ m = (readoutCount f m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcnt_pos.le, inv_mul_cancel₀ hm_ne, Real.rpow_one]
  rwa [mul_pow, hrpow] at hpow

/-- The smallest positive singularity `r` of `g_f(z)` is `2^{-C_f}` (`writeup.tex:166`). -/
theorem smallestPosSingularity_eq {k b : ℕ} (f : KMer k → Fin b) :
    smallestPosSingularity f = ((2 : ℝ) ^ capacity f)⁻¹ := by
  let r : ℝ := ((2 : ℝ) ^ capacity f)⁻¹
  let S : Set ℝ := { z : ℝ | 0 < z ∧ ¬ Summable (fun m : ℕ => (readoutCount f m : ℝ) * z ^ m) }
  have hr_pos : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hr_mem : r ∈ S := ⟨hr_pos, not_summable_readoutCount_mul_pow_of_inv_le f le_rfl⟩
  have hlb : ∀ z ∈ S, r ≤ z := by
    rintro z ⟨hz_pos, hnsum⟩
    by_contra! hlt
    exact hnsum (summable_readoutCount_mul_pow_of_lt_inv f hz_pos.le hlt)
  exact le_antisymm (csInf_le ⟨r, hlb⟩ hr_mem) (le_csInf ⟨r, hr_mem⟩ hlb)

/-- The smallest positive singularity `r` of `g_f(z)` is strictly positive. -/
theorem smallestPosSingularity_pos {k b : ℕ} (f : KMer k → Fin b) :
    0 < smallestPosSingularity f := by
  rw [smallestPosSingularity_eq]
  exact inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

theorem one_div_smallestPosSingularity {k b : ℕ} (f : KMer k → Fin b) :
    1 / smallestPosSingularity f = (2 : ℝ) ^ capacity f := by
  rw [smallestPosSingularity_eq, one_div, inv_inv]

/-- **Exponential Growth Formula / Root Convergence (`writeup.tex:166`)**:
Since `N_m = [z^m] g_f(z)` is non-negative and monotonically non-decreasing in `m`,
$$\lim_{m \to \infty} ([z^m] g_f(z))^{1/m} = \frac{1}{r}$$
where `r = smallestPosSingularity f` is the smallest positive singularity of `g_f(z)`. -/
theorem tendsto_readoutCount_rpow_inv_smallestPosSingularity {k b : ℕ} (f : KMer k → Fin b) :
    Tendsto (fun m : ℕ => (readoutCount f m : ℝ) ^ ((m : ℝ)⁻¹))
      atTop (𝓝 (1 / smallestPosSingularity f)) := by
  rw [one_div_smallestPosSingularity]
  exact tendsto_readoutCount_rpow_inv f

/-! ## 2. Re-Indexing the Subset-Construction DFA onto `Fin (2 ^ (4 ^ (k - 1)))` -/

/-- State bijection `2^{{A, C, G, T}^{k-1}} ≃ Fin (2 ^ (4 ^ (k - 1)))` sending the initial DFA
state `Set.univ` to `0` (`writeup.tex:130, 145`). -/
noncomputable def nanoporeDFAStateEquiv (k : ℕ) :
    Set (KMer (k - 1)) ≃ Fin (2 ^ (4 ^ (k - 1))) :=
  let e := Fintype.equivFinOfCardEq (card_nanoporeDFA_states k)
  e.trans (Equiv.swap (e Set.univ) ⟨0, by positivity⟩)

@[simp]
theorem nanoporeDFAStateEquiv_univ (k : ℕ) :
    nanoporeDFAStateEquiv k Set.univ = ⟨0, by positivity⟩ := by
  dsimp [nanoporeDFAStateEquiv]
  simp

/-- The subset-construction DFA `M'` re-indexed onto `Fin (2 ^ (4 ^ (k - 1)))` with start state `0`
(`writeup.tex:145-151`). -/
noncomputable def nanoporeDFAFin {k b : ℕ} (f : KMer k → Fin b) :
    DFA (Fin b) (Fin (2 ^ (4 ^ (k - 1)))) where
  step q a := nanoporeDFAStateEquiv k
    ((nanoporeDFA f).step ((nanoporeDFAStateEquiv k).symm q) a)
  start := nanoporeDFAStateEquiv k (nanoporeDFA f).start
  accept := (nanoporeDFAStateEquiv k).symm ⁻¹' (nanoporeDFA f).accept

noncomputable instance instDecidableMemNanoporeDFAFinAccept {k b : ℕ} (f : KMer k → Fin b) :
    DecidablePred (· ∈ (nanoporeDFAFin f).accept) :=
  Classical.decPred _

/-- The start state of `nanoporeDFAFin f` is `0`. -/
theorem nanoporeDFAFin_start {k b : ℕ} (f : KMer k → Fin b) :
    (nanoporeDFAFin f).start = ⟨0, by positivity⟩ := by
  change nanoporeDFAStateEquiv k (nanoporeDFA f).start = _
  rw [nanoporeDFA_start]
  exact nanoporeDFAStateEquiv_univ k

private theorem nanoporeDFAFin_evalFrom {k b : ℕ} (f : KMer k → Fin b)
    (q : Set (KMer (k - 1))) (w : List (Fin b)) :
    (nanoporeDFAFin f).evalFrom (nanoporeDFAStateEquiv k q) w =
      nanoporeDFAStateEquiv k ((nanoporeDFA f).evalFrom q w) := by
  induction w generalizing q with
  | nil =>
    rfl
  | cons a w ih =>
    simp only [DFA.evalFrom_cons]
    change (nanoporeDFAFin f).evalFrom
        (nanoporeDFAStateEquiv k
          ((nanoporeDFA f).step ((nanoporeDFAStateEquiv k).symm (nanoporeDFAStateEquiv k q)) a))
        w = _
    rw [Equiv.symm_apply_apply]
    exact ih _

/-- Transporting `nanoporeDFA f` along `nanoporeDFAStateEquiv k` preserves its accepted language. -/
theorem nanoporeDFAFin_accepts_eq {k b : ℕ} (f : KMer k → Fin b) :
    (nanoporeDFAFin f).accepts = (nanoporeDFA f).accepts := by
  ext w
  simp only [DFA.mem_accepts, DFA.eval]
  change (nanoporeDFAStateEquiv k).symm
      ((nanoporeDFAFin f).evalFrom (nanoporeDFAStateEquiv k (nanoporeDFA f).start) w) ∈
      (nanoporeDFA f).accept ↔ _
  rw [nanoporeDFAFin_evalFrom, Equiv.symm_apply_apply]

/-- For `1 ≤ k`, the number of length-`m` strings accepted by `nanoporeDFAFin f` equals
`readoutCount f m`. -/
theorem dfaAcceptedCount_nanoporeDFAFin {k b : ℕ} (f : KMer k → Fin b) (hk : 1 ≤ k) (m : ℕ) :
    dfaAcceptedCount (nanoporeDFAFin f) m = readoutCount f m := by
  rw [← dfaAcceptedCount_nanoporeDFA f hk m, dfaAcceptedCount_def, dfaAcceptedCount_def]
  congr 1
  ext c
  rw [mem_dfaAcceptedWords_iff, mem_dfaAcceptedWords_iff, nanoporeDFAFin_accepts_eq]

/-! ## 3. Algorithm 1 Transfer Matrix and Rational Generating Function (`writeup.tex:146-154`) -/

/-- The augmented transfer matrix `T` of size `(2^{4^{k-1}} + 1) × (2^{4^{k-1}} + 1)` built in
Algorithm 1 (`writeup.tex:146-151`). -/
noncomputable def algorithm1TransferMatrix {k b : ℕ} (f : KMer k → Fin b) :
    Matrix (Fin (2 ^ (4 ^ (k - 1)) + 1)) (Fin (2 ^ (4 ^ (k - 1)) + 1)) ℝ :=
  augmentedTransferMatrix (nanoporeDFAFin f)

/-- The polynomial matrix `I - X • T` over `ℝ[X]` associated with a real transfer matrix `T`. -/
noncomputable def transferCharMatrix {N : ℕ} (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (Polynomial ℝ) :=
  1 - (Polynomial.X : Polynomial ℝ) • T.map Polynomial.C

/-- The `(N, 0)` polynomial minor `(I - X • T : N, 0)` over `ℝ[X]`. -/
noncomputable def transferMinorPoly {N : ℕ} (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin N) (Fin N) (Polynomial ℝ) :=
  (transferCharMatrix T).submatrix (Fin.last N).succAbove (0 : Fin (N + 1)).succAbove

/-- The unreduced denominator polynomial `det(I - X • T) ∈ ℝ[X]` from Algorithm 1
(`writeup.tex:152`). -/
noncomputable def algorithm1RawDenomPoly {k b : ℕ} (f : KMer k → Fin b) : Polynomial ℝ :=
  (transferCharMatrix (algorithm1TransferMatrix f)).det

/-- The unreduced minor determinant `det(I - X • T : 2^{|Q|}, 0) ∈ ℝ[X]` from Algorithm 1
(`writeup.tex:152`). -/
noncomputable def algorithm1RawMinorPoly {k b : ℕ} (f : KMer k → Fin b) : Polynomial ℝ :=
  (transferMinorPoly (algorithm1TransferMatrix f)).det

private theorem map_evalRingHom_transferCharMatrix {N : ℕ}
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (z : ℝ) :
    (transferCharMatrix T).map (Polynomial.evalRingHom z) = 1 - z • T := by
  ext u v
  simp only [transferCharMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.coe_evalRingHom]
  by_cases huv : u = v
  · subst huv
    simp
    ring
  · simp [Matrix.one_apply_ne huv]
    ring

private theorem map_evalRingHom_transferMinorPoly {N : ℕ}
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (z : ℝ) :
    (transferMinorPoly T).map (Polynomial.evalRingHom z) = transferMinor T z := by
  ext i j
  rw [transferMinor_apply]
  change Polynomial.evalRingHom z
      (transferCharMatrix T ((Fin.last N).succAbove i) ((0 : Fin (N + 1)).succAbove j)) = _
  rw [← Matrix.map_apply (f := Polynomial.evalRingHom z), map_evalRingHom_transferCharMatrix]

/-- Evaluating `algorithm1RawDenomPoly f` at `z` gives `det(I - zT)`. -/
theorem algorithm1RawDenomPoly_eval {k b : ℕ} (f : KMer k → Fin b) (z : ℝ) :
    (algorithm1RawDenomPoly f).eval z = (1 - z • algorithm1TransferMatrix f).det := by
  rw [algorithm1RawDenomPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det,
    RingHom.mapMatrix_apply, map_evalRingHom_transferCharMatrix]

/-- `algorithm1RawDenomPoly f` evaluates to `1` at `0`. -/
theorem algorithm1RawDenomPoly_eval_zero {k b : ℕ} (f : KMer k → Fin b) :
    (algorithm1RawDenomPoly f).eval 0 = 1 := by
  rw [algorithm1RawDenomPoly_eval, zero_smul, sub_zero, Matrix.det_one]

/-- `algorithm1RawDenomPoly f` is nonzero. -/
theorem algorithm1RawDenomPoly_ne_zero {k b : ℕ} (f : KMer k → Fin b) :
    algorithm1RawDenomPoly f ≠ 0 := by
  intro h0
  have h1 := algorithm1RawDenomPoly_eval_zero f
  rw [h0, Polynomial.eval_zero] at h1
  exact zero_ne_one h1

/-- Evaluating `algorithm1RawMinorPoly f` at `z` gives `det(I - zT : 2^{|Q|}, 0)`. -/
theorem algorithm1RawMinorPoly_eval {k b : ℕ} (f : KMer k → Fin b) (z : ℝ) :
    (algorithm1RawMinorPoly f).eval z = (transferMinor (algorithm1TransferMatrix f) z).det := by
  rw [algorithm1RawMinorPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det,
    RingHom.mapMatrix_apply, map_evalRingHom_transferMinorPoly]

/-- At `z = 0`, the minor determinant vanishes because column `N - 1` of `transferMinor T 0` is
identically zero. -/
theorem algorithm1RawMinorPoly_eval_zero {k b : ℕ} (f : KMer k → Fin b) :
    (algorithm1RawMinorPoly f).eval 0 = 0 := by
  rw [algorithm1RawMinorPoly_eval]
  let N : ℕ := 2 ^ (4 ^ (k - 1))
  have hNpos : 0 < N := by positivity
  let j₀ : Fin N := ⟨N - 1, Nat.sub_lt hNpos Nat.one_pos⟩
  refine Matrix.det_eq_zero_of_column_eq_zero j₀ fun i => ?_
  rw [transferMinor_apply, zero_smul, sub_zero]
  refine Matrix.one_apply_ne ?_
  intro hEq
  have hval : ((Fin.last N).succAbove i).val = ((0 : Fin (N + 1)).succAbove j₀).val :=
    congrArg Fin.val hEq
  rw [Fin.succAbove_last, Fin.val_castSucc, Fin.succAbove_zero, Fin.val_succ] at hval
  have hi : i.val < N := i.isLt
  have hj : j₀.val = N - 1 := rfl
  omega

/-- `Polynomial.X` divides `algorithm1RawMinorPoly f`. -/
theorem X_dvd_algorithm1RawMinorPoly {k b : ℕ} (f : KMer k → Fin b) :
    Polynomial.X ∣ algorithm1RawMinorPoly f := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  exact algorithm1RawMinorPoly_eval_zero f

/-- The unreduced numerator polynomial `(-1)^{2^{|Q|}} * (det(I - X • T : 2^{|Q|}, 0) / X) ∈ ℝ[X]`
after cancelling the factor `X` in Algorithm 1 (`writeup.tex:152`). -/
noncomputable def algorithm1NumPoly {k b : ℕ} (f : KMer k → Fin b) : Polynomial ℝ :=
  (-1 : Polynomial ℝ) ^ (2 ^ (4 ^ (k - 1))) * (algorithm1RawMinorPoly f /ₘ Polynomial.X)

/-- Multiplying `algorithm1NumPoly f` by `X` recovers
`(-1)^{2^{|Q|}} * algorithm1RawMinorPoly f`. -/
theorem X_mul_algorithm1NumPoly {k b : ℕ} (f : KMer k → Fin b) :
    Polynomial.X * algorithm1NumPoly f =
      (-1 : Polynomial ℝ) ^ (2 ^ (4 ^ (k - 1))) * algorithm1RawMinorPoly f := by
  have hdiv : Polynomial.X * (algorithm1RawMinorPoly f /ₘ Polynomial.X) =
      algorithm1RawMinorPoly f := by
    have hmod := Polynomial.modByMonic_add_div (algorithm1RawMinorPoly f) Polynomial.X
    rw [Polynomial.modByMonic_X, algorithm1RawMinorPoly_eval_zero, map_zero, zero_add] at hmod
    exact hmod
  rw [algorithm1NumPoly, mul_left_comm, hdiv]

/-! ## 4. Simplification of `g_f(z)` and Algorithm 1 Output (`writeup.tex:153-154`) -/

/-- Greatest common divisor of the raw numerator and denominator polynomials of `g_f(z)` in the
Euclidean domain `ℝ[X]`. -/
noncomputable def algorithm1CommonFactor {k b : ℕ} (f : KMer k → Fin b) : Polynomial ℝ :=
  EuclideanDomain.gcd (algorithm1NumPoly f) (algorithm1RawDenomPoly f)

theorem algorithm1CommonFactor_ne_zero {k b : ℕ} (f : KMer k → Fin b) :
    algorithm1CommonFactor f ≠ 0 := by
  intro h0
  have hdvd : algorithm1CommonFactor f ∣ algorithm1RawDenomPoly f :=
    EuclideanDomain.gcd_dvd_right _ _
  rw [h0, zero_dvd_iff] at hdvd
  exact algorithm1RawDenomPoly_ne_zero f hdvd

/-- Simplified numerator polynomial of `g_f(z)` after cancelling common factors
(`writeup.tex:153`). -/
noncomputable def algorithm1ReducedNum {k b : ℕ} (f : KMer k → Fin b) : Polynomial ℝ :=
  algorithm1NumPoly f / algorithm1CommonFactor f

/-- Simplified denominator polynomial of `g_f(z)` after cancelling common factors
(`writeup.tex:153`). -/
noncomputable def algorithm1ReducedDenom {k b : ℕ} (f : KMer k → Fin b) : Polynomial ℝ :=
  algorithm1RawDenomPoly f / algorithm1CommonFactor f

theorem algorithm1CommonFactor_mul_reducedNum {k b : ℕ} (f : KMer k → Fin b) :
    algorithm1CommonFactor f * algorithm1ReducedNum f = algorithm1NumPoly f := by
  have hmod : algorithm1NumPoly f % algorithm1CommonFactor f = 0 :=
    EuclideanDomain.mod_eq_zero.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have h := EuclideanDomain.div_add_mod (algorithm1NumPoly f) (algorithm1CommonFactor f)
  rw [hmod, add_zero] at h
  exact h

theorem algorithm1CommonFactor_mul_reducedDenom {k b : ℕ} (f : KMer k → Fin b) :
    algorithm1CommonFactor f * algorithm1ReducedDenom f = algorithm1RawDenomPoly f := by
  have hmod : algorithm1RawDenomPoly f % algorithm1CommonFactor f = 0 :=
    EuclideanDomain.mod_eq_zero.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have h := EuclideanDomain.div_add_mod (algorithm1RawDenomPoly f) (algorithm1CommonFactor f)
  rw [hmod, add_zero] at h
  exact h

/-- The simplified numerator and denominator polynomials of `g_f(z)` are coprime in `ℝ[X]`. -/
theorem isCoprime_algorithm1ReducedNum_reducedDenom {k b : ℕ} (f : KMer k → Fin b) :
    IsCoprime (algorithm1ReducedNum f) (algorithm1ReducedDenom f) := by
  let a := EuclideanDomain.gcdA (algorithm1NumPoly f) (algorithm1RawDenomPoly f)
  let b' := EuclideanDomain.gcdB (algorithm1NumPoly f) (algorithm1RawDenomPoly f)
  refine ⟨a, b', ?_⟩
  have hbez : algorithm1CommonFactor f =
      algorithm1NumPoly f * a + algorithm1RawDenomPoly f * b' :=
    EuclideanDomain.gcd_eq_gcd_ab (algorithm1NumPoly f) (algorithm1RawDenomPoly f)
  have hfac : algorithm1CommonFactor f *
      (a * algorithm1ReducedNum f + b' * algorithm1ReducedDenom f) =
      algorithm1CommonFactor f * 1 := by
    calc algorithm1CommonFactor f *
          (a * algorithm1ReducedNum f + b' * algorithm1ReducedDenom f)
        = (algorithm1CommonFactor f * algorithm1ReducedNum f) * a +
            (algorithm1CommonFactor f * algorithm1ReducedDenom f) * b' := by ring
      _ = algorithm1NumPoly f * a + algorithm1RawDenomPoly f * b' := by
          rw [algorithm1CommonFactor_mul_reducedNum, algorithm1CommonFactor_mul_reducedDenom]
      _ = algorithm1CommonFactor f := hbez.symm
      _ = algorithm1CommonFactor f * 1 := (mul_one _).symm
  exact mul_left_cancel₀ (algorithm1CommonFactor_ne_zero f) hfac

theorem algorithm1ReducedDenom_ne_zero {k b : ℕ} (f : KMer k → Fin b) :
    algorithm1ReducedDenom f ≠ 0 := by
  intro h0
  have h := algorithm1CommonFactor_mul_reducedDenom f
  rw [h0, mul_zero] at h
  exact algorithm1RawDenomPoly_ne_zero f h.symm

theorem algorithm1ReducedDenom_eval_zero_ne_zero {k b : ℕ} (f : KMer k → Fin b) :
    (algorithm1ReducedDenom f).eval 0 ≠ 0 := by
  intro h0
  have h := congrArg (Polynomial.eval 0) (algorithm1CommonFactor_mul_reducedDenom f)
  rw [Polynomial.eval_mul, h0, mul_zero, algorithm1RawDenomPoly_eval_zero] at h
  exact zero_ne_one h

/-- **Algorithm 1, Step 8 (`writeup.tex:153`)**: the smallest positive real root `r` of the
simplified denominator polynomial of `g_f(z)`. -/
noncomputable def algorithm1Root {k b : ℕ} (f : KMer k → Fin b) : ℝ :=
  sInf { r : ℝ | 0 < r ∧ (algorithm1ReducedDenom f).eval r = 0 }

/-- **Algorithm 1, Step 9 (`writeup.tex:154`, `\label{alg:Rf}`)**: the output `log₂ (1 / r)`
returned by Algorithm 1, where `r = algorithm1Root f` is the smallest positive real root of the
simplified denominator of `g_f(z)`. -/
noncomputable def algorithm1Output {k b : ℕ} (f : KMer k → Fin b) : ℝ :=
  Real.logb 2 (1 / algorithm1Root f)

theorem algorithm1Output_def {k b : ℕ} (f : KMer k → Fin b) :
    algorithm1Output f = Real.logb 2 (1 / algorithm1Root f) := by
  rfl

/-! ## 5. Formal Power Series Identity and Proof of Theorem 2 (`writeup.tex:158-172`) -/

/-- Formal power series identity for Algorithm 1: in `PowerSeries ℝ`,
`(algorithm1ReducedDenom f) * (∑_m N_m X^m) = algorithm1ReducedNum f`. -/
theorem algorithm1ReducedDenom_mul_generatingPowerSeries {k b : ℕ}
    (f : KMer k → Fin b) (hk : 1 ≤ k) :
    (algorithm1ReducedDenom f : PowerSeries ℝ) *
      PowerSeries.mk (fun m : ℕ => (readoutCount f m : ℝ)) =
      (algorithm1ReducedNum f : PowerSeries ℝ) := by
  let N : ℕ := 2 ^ (4 ^ (k - 1))
  have : NeZero N := ⟨by positivity⟩
  let T := algorithm1TransferMatrix f
  let φ : Polynomial ℝ →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom
  let A_ps : Matrix (Fin (N + 1)) (Fin (N + 1)) (PowerSeries ℝ) :=
    (transferCharMatrix T).map φ
  let S_ps : Matrix (Fin (N + 1)) (Fin (N + 1)) (PowerSeries ℝ) :=
    fun u v => PowerSeries.mk (fun r : ℕ => (T ^ r) u v)
  have hA_ps : A_ps = 1 - (PowerSeries.X : PowerSeries ℝ) • T.map PowerSeries.C := by
    ext u v
    simp only [A_ps, transferCharMatrix, φ, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
      Polynomial.coe_C]
    by_cases huv : u = v
    · subst huv
      simp
    · simp [Matrix.one_apply_ne huv]
  have hInv : A_ps * S_ps = 1 := by
    rw [hA_ps, Matrix.sub_mul, Matrix.one_mul]
    ext u v n
    rw [Matrix.sub_apply, map_sub]
    cases n with
    | zero =>
      have h0 : PowerSeries.coeff 0
          ((((PowerSeries.X : PowerSeries ℝ) • T.map PowerSeries.C) * S_ps) u v) = 0 := by
        rw [Matrix.mul_apply, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, mul_assoc,
          PowerSeries.coeff_zero_X_mul]
      rw [h0, sub_zero]
      simp only [S_ps, PowerSeries.coeff_mk, pow_zero]
      by_cases huv : u = v
      · subst huv
        simp
      · simp [Matrix.one_apply_ne huv]
    | succ n =>
      have hsucc : PowerSeries.coeff (n + 1)
          ((((PowerSeries.X : PowerSeries ℝ) • T.map PowerSeries.C) * S_ps) u v) =
          (T * T ^ n) u v := by
        rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, mul_assoc,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
        simp [S_ps]
      rw [hsucc]
      simp only [S_ps, PowerSeries.coeff_mk, pow_succ', sub_self]
      by_cases huv : u = v
      · subst huv
        simp
      · simp [Matrix.one_apply_ne huv]
  have hadj : A_ps.adjugate * (A_ps * S_ps) = A_ps.adjugate := by
    rw [hInv, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at hadj
  have hentry : A_ps.det * S_ps 0 (Fin.last N) = A_ps.adjugate 0 (Fin.last N) := by
    have h0 := congrFun (congrFun hadj 0) (Fin.last N)
    simpa [Matrix.smul_apply, smul_eq_mul] using h0
  have hdetA : A_ps.det = (algorithm1RawDenomPoly f : PowerSeries ℝ) := by
    change ((transferCharMatrix T).map φ).det = φ (transferCharMatrix T).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hadjA : A_ps.adjugate 0 (Fin.last N) =
      PowerSeries.X * (algorithm1NumPoly f : PowerSeries ℝ) := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, Fin.val_last]
    have hsub : A_ps.submatrix (Fin.last N).succAbove (0 : Fin (N + 1)).succAbove =
        (transferMinorPoly T).map φ := rfl
    rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (-1 : PowerSeries ℝ) ^ N * φ (algorithm1RawMinorPoly f) =
      PowerSeries.X * φ (algorithm1NumPoly f)
    have hX := congrArg φ (X_mul_algorithm1NumPoly f)
    simp only [φ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_X,
      Polynomial.coe_pow, Polynomial.coe_neg, Polynomial.coe_one] at hX ⊢
    exact hX.symm
  let G : PowerSeries ℝ := PowerSeries.mk (fun m : ℕ => (readoutCount f m : ℝ))
  have hS0 : S_ps 0 (Fin.last N) = PowerSeries.X * G := by
    refine PowerSeries.ext fun n => ?_
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul]
      simp only [S_ps, PowerSeries.coeff_mk]
      exact augmentedTransferMatrix_pow_zero_zero_last (nanoporeDFAFin f)
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [S_ps, G, PowerSeries.coeff_mk]
      have hstart : (nanoporeDFAFin f).start = 0 := nanoporeDFAFin_start f
      dsimp only [T, algorithm1TransferMatrix, N]
      rw [augmentedTransferMatrix_pow_succ_zero_last (nanoporeDFAFin f) hstart n,
        dfaAcceptedCount_nanoporeDFAFin f hk n]
  rw [hdetA, hadjA, hS0] at hentry
  have hXne : (PowerSeries.X : PowerSeries ℝ) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp at h1
  have hraw : (algorithm1RawDenomPoly f : PowerSeries ℝ) * G =
      (algorithm1NumPoly f : PowerSeries ℝ) := by
    apply mul_left_cancel₀ hXne
    calc PowerSeries.X * ((algorithm1RawDenomPoly f : PowerSeries ℝ) * G)
        = (algorithm1RawDenomPoly f : PowerSeries ℝ) * (PowerSeries.X * G) := by ring
      _ = PowerSeries.X * (algorithm1NumPoly f : PowerSeries ℝ) := hentry
  have hdne : (algorithm1CommonFactor f : PowerSeries ℝ) ≠ 0 := by
    intro h0
    apply algorithm1CommonFactor_ne_zero f
    ext n
    have hn := congrArg (PowerSeries.coeff n) h0
    simpa using hn
  apply mul_left_cancel₀ hdne
  calc (algorithm1CommonFactor f : PowerSeries ℝ) *
        ((algorithm1ReducedDenom f : PowerSeries ℝ) * G)
      = ((algorithm1CommonFactor f * algorithm1ReducedDenom f : Polynomial ℝ) : PowerSeries ℝ) *
          G := by
        rw [Polynomial.coe_mul, mul_assoc]
    _ = (algorithm1RawDenomPoly f : PowerSeries ℝ) * G := by
        rw [algorithm1CommonFactor_mul_reducedDenom]
    _ = (algorithm1NumPoly f : PowerSeries ℝ) := hraw
    _ = ((algorithm1CommonFactor f * algorithm1ReducedNum f : Polynomial ℝ) : PowerSeries ℝ) := by
        rw [algorithm1CommonFactor_mul_reducedNum]
    _ = (algorithm1CommonFactor f : PowerSeries ℝ) * (algorithm1ReducedNum f : PowerSeries ℝ) := by
        rw [Polynomial.coe_mul]

private theorem summable_and_tsum_shift (u : ℕ → ℝ) (hu : Summable u) (j : ℕ) :
    Summable (fun n : ℕ => if j ≤ n then u (n - j) else 0) ∧
      (∑' n : ℕ, if j ≤ n then u (n - j) else 0) = ∑' m : ℕ, u m := by
  induction j with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, tsub_zero]
    exact ⟨hu, trivial⟩
  | succ j ih =>
    have hstep : (fun n : ℕ => if j + 1 ≤ n + 1 then u (n + 1 - (j + 1)) else 0) =
        fun n : ℕ => if j ≤ n then u (n - j) else 0 := by
      funext n
      simp
    have hsum : Summable (fun n : ℕ => if j + 1 ≤ n then u (n - (j + 1)) else 0) := by
      rw [← summable_nat_add_iff 1]
      simpa [hstep] using ih.1
    refine ⟨hsum, ?_⟩
    rw [hsum.tsum_eq_zero_add]
    have h0 : ¬ (j + 1 ≤ 0) := by omega
    rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim), zero_add]
    simpa [hstep] using ih.2

private theorem eval_mul_tsum_eq_eval_of_powerSeries_eq
    (P Q : Polynomial ℝ) (a : ℕ → ℝ)
    (hPS : (Q : PowerSeries ℝ) * PowerSeries.mk a = (P : PowerSeries ℝ))
    {z : ℝ} (hsum : Summable (fun m : ℕ => a m * z ^ m)) :
    Q.eval z * (∑' m : ℕ, a m * z ^ m) = P.eval z := by
  let D : ℕ := Q.natDegree + 1
  have hQ : Q.eval z = ∑ j ∈ Finset.range D, Q.coeff j * z ^ j :=
    Polynomial.eval_eq_sum_range (p := Q) z
  let g : ℕ → ℕ → ℝ := fun j n =>
    if j ≤ n then (Q.coeff j * z ^ j) * (a (n - j) * z ^ (n - j)) else 0
  have hg : ∀ j : ℕ,
      Summable (g j) ∧ (∑' n : ℕ, g j n) = (Q.coeff j * z ^ j) * (∑' m : ℕ, a m * z ^ m) := by
    intro j
    have hj := summable_and_tsum_shift (fun m => (Q.coeff j * z ^ j) * (a m * z ^ m))
      (hsum.mul_left _) j
    refine ⟨hj.1, hj.2.trans tsum_mul_left⟩
  calc Q.eval z * (∑' m : ℕ, a m * z ^ m)
      = ∑ j ∈ Finset.range D, (Q.coeff j * z ^ j) * (∑' m : ℕ, a m * z ^ m) := by
        rw [hQ, Finset.sum_mul]
    _ = ∑ j ∈ Finset.range D, ∑' n : ℕ, g j n := by
        refine Finset.sum_congr rfl fun j _ => (hg j).2.symm
    _ = ∑' n : ℕ, ∑ j ∈ Finset.range D, g j n :=
        (Summable.tsum_finsetSum (fun j _ => (hg j).1)).symm
    _ = ∑' n : ℕ, P.coeff n * z ^ n := by
        congr 1
        funext n
        have hcoeff : ∑ j ∈ Finset.range (n + 1), Q.coeff j * a (n - j) = P.coeff n := by
          have h := congrArg (PowerSeries.coeff n) hPS
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i k => PowerSeries.coeff i (Q : PowerSeries ℝ) *
              PowerSeries.coeff k (PowerSeries.mk a))] at h
          simpa using h
        have hsum_eq : ∑ j ∈ Finset.range D, g j n =
            (∑ j ∈ Finset.range (n + 1), Q.coeff j * a (n - j)) * z ^ n := by
          have h1 : ∑ j ∈ Finset.range D, g j n =
              (∑ j ∈ Finset.range D, if j ≤ n then Q.coeff j * a (n - j) else 0) * z ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [g]
            split_ifs with hjn
            · have hpow : z ^ j * z ^ (n - j) = z ^ n := by
                rw [← pow_add, Nat.add_sub_of_le hjn]
              calc (Q.coeff j * z ^ j) * (a (n - j) * z ^ (n - j))
                  = (Q.coeff j * a (n - j)) * (z ^ j * z ^ (n - j)) := by ring
                _ = (Q.coeff j * a (n - j)) * z ^ n := by rw [hpow]
            · ring
          rw [h1]
          congr 1
          have hfilter : (∑ j ∈ Finset.range D, if j ≤ n then Q.coeff j * a (n - j) else 0) =
              ∑ j ∈ Finset.range (min D (n + 1)), Q.coeff j * a (n - j) := by
            rw [← Finset.sum_filter]
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
            omega
          rw [hfilter]
          by_cases hDn : D ≤ n + 1
          · rw [min_eq_left hDn]
            refine Finset.sum_subset (Finset.range_mono hDn) fun j hj hjnot => ?_
            have hgt : Q.natDegree < j := by
              rw [Finset.mem_range] at hjnot
              dsimp [D] at hjnot
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
          · rw [min_eq_right (Nat.le_of_not_ge hDn)]
        rw [hsum_eq, hcoeff]
    _ = ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * z ^ n := by
        refine tsum_eq_sum fun n hn => ?_
        rw [Finset.mem_range] at hn
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    _ = P.eval z := (Polynomial.eval_eq_sum_range (p := P) z).symm

/-- Analytic rational identity on `[0, 2^{-C_f})`: for every `0 ≤ z < 2^{-C_f}`,
`(algorithm1ReducedDenom f).eval z * generatingSeries f z = (algorithm1ReducedNum f).eval z`. -/
theorem algorithm1ReducedDenom_eval_mul_generatingSeries {k b : ℕ}
    (f : KMer k → Fin b) (hk : 1 ≤ k) {z : ℝ}
    (hz₀ : 0 ≤ z) (hz : z < ((2 : ℝ) ^ capacity f)⁻¹) :
    (algorithm1ReducedDenom f).eval z * generatingSeries f z =
      (algorithm1ReducedNum f).eval z :=
  eval_mul_tsum_eq_eval_of_powerSeries_eq
    (algorithm1ReducedNum f) (algorithm1ReducedDenom f)
    (fun m => (readoutCount f m : ℝ))
    (algorithm1ReducedDenom_mul_generatingPowerSeries f hk)
    (summable_readoutCount_mul_pow_of_lt_inv f hz₀ hz)

/-- The simplified denominator has no roots in `[0, 2^{-C_f})`. -/
theorem algorithm1ReducedDenom_eval_ne_zero_of_lt {k b : ℕ}
    (f : KMer k → Fin b) (hk : 1 ≤ k) {z : ℝ}
    (hz₀ : 0 ≤ z) (hz : z < ((2 : ℝ) ^ capacity f)⁻¹) :
    (algorithm1ReducedDenom f).eval z ≠ 0 := by
  intro hQ0
  have hP0 : (algorithm1ReducedNum f).eval z = 0 := by
    have h := algorithm1ReducedDenom_eval_mul_generatingSeries f hk hz₀ hz
    rw [hQ0, zero_mul] at h
    exact h.symm
  rcases isCoprime_algorithm1ReducedNum_reducedDenom f with ⟨a, b', hab⟩
  have h1 := congrArg (Polynomial.eval z) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hP0, hQ0, mul_zero,
    add_zero] at h1
  exact zero_ne_one h1

/-- Fekete lower bound on the generating series: for `0 ≤ z < r₀ = 2^{-C_f}`,
`(1 - z / r₀)⁻¹ ≤ generatingSeries f z`. -/
private theorem inv_one_sub_div_le_generatingSeries {k b : ℕ} (f : KMer k → Fin b)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz : z < ((2 : ℝ) ^ capacity f)⁻¹) :
    (1 - z / ((2 : ℝ) ^ capacity f)⁻¹)⁻¹ ≤ generatingSeries f z := by
  let c : ℝ := (2 : ℝ) ^ capacity f
  let r₀ : ℝ := c⁻¹
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hr₀_pos : 0 < r₀ := inv_pos.mpr hc_pos
  have hq0 : 0 ≤ z / r₀ := div_nonneg hz₀ hr₀_pos.le
  have hq1 : z / r₀ < 1 := (div_lt_one hr₀_pos).mpr hz
  have hgeom : Summable (fun m : ℕ => (z / r₀) ^ m) :=
    summable_geometric_of_lt_one hq0 hq1
  have hsum : Summable (fun m : ℕ => (readoutCount f m : ℝ) * z ^ m) :=
    summable_readoutCount_mul_pow_of_lt_inv f hz₀ hz
  rw [← tsum_geometric_of_lt_one hq0 hq1, generatingSeries]
  refine hgeom.tsum_le_tsum (fun m => ?_) hsum
  have hqeq : z / r₀ = c * z := by
    dsimp [r₀]
    rw [div_inv_eq_mul, mul_comm]
  rw [hqeq, mul_pow]
  exact mul_le_mul_of_nonneg_right (two_rpow_capacity_pow_le_readoutCount f m) (pow_nonneg hz₀ m)

/-- The simplified denominator vanishes at `r₀ = 2^{-C_f}`. -/
theorem algorithm1ReducedDenom_eval_inv_two_rpow_capacity {k b : ℕ}
    (f : KMer k → Fin b) (hk : 1 ≤ k) :
    (algorithm1ReducedDenom f).eval ((2 : ℝ) ^ capacity f)⁻¹ = 0 := by
  by_contra hQne
  let r₀ : ℝ := ((2 : ℝ) ^ capacity f)⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  let zseq : ℕ → ℝ := fun n => r₀ * (1 - 1 / ((n : ℝ) + 2))
  have hz_bounds : ∀ n : ℕ, 0 ≤ zseq n ∧ zseq n < r₀ := by
    intro n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfrac_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hfrac_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hn2
    refine ⟨mul_nonneg hr₀_pos.le (by linarith), ?_⟩
    dsimp [zseq]
    nlinarith
  have hz_tendsto : Tendsto zseq atTop (𝓝 r₀) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp hadd).congr fun n => (one_div _).symm
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have h2 := h1.const_mul r₀
    simpa [zseq] using h2
  have hP_lim : Tendsto (fun n : ℕ => (algorithm1ReducedNum f).eval (zseq n)) atTop
      (𝓝 ((algorithm1ReducedNum f).eval r₀)) :=
    (algorithm1ReducedNum f).continuous.continuousAt.tendsto.comp hz_tendsto
  have hQ_lim : Tendsto (fun n : ℕ => (algorithm1ReducedDenom f).eval (zseq n)) atTop
      (𝓝 ((algorithm1ReducedDenom f).eval r₀)) :=
    (algorithm1ReducedDenom f).continuous.continuousAt.tendsto.comp hz_tendsto
  have hdiv_lim : Tendsto (fun n : ℕ => generatingSeries f (zseq n)) atTop
      (𝓝 ((algorithm1ReducedNum f).eval r₀ / (algorithm1ReducedDenom f).eval r₀)) := by
    refine (hP_lim.div hQ_lim hQne).congr fun n => ?_
    have ⟨hz0, hzlt⟩ := hz_bounds n
    have hQn := algorithm1ReducedDenom_eval_ne_zero_of_lt f hk hz0 hzlt
    have heq := algorithm1ReducedDenom_eval_mul_generatingSeries f hk hz0 hzlt
    exact (div_eq_iff hQn).mpr (by linarith)
  let L : ℝ := (algorithm1ReducedNum f).eval r₀ / (algorithm1ReducedDenom f).eval r₀
  have hev : ∀ᶠ n : ℕ in atTop, generatingSeries f (zseq n) < L + 1 :=
    hdiv_lim.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  let n : ℕ := max N₀ (Nat.ceil (max L 0) + 1)
  have hlt : generatingSeries f (zseq n) < L + 1 := hN₀ n (le_max_left _ _)
  have hge : (n : ℝ) + 2 ≤ generatingSeries f (zseq n) := by
    have ⟨hz0, hzlt⟩ := hz_bounds n
    have hlow := inv_one_sub_div_le_generatingSeries f hz0 hzlt
    have hsimp : (1 - zseq n / r₀)⁻¹ = (n : ℝ) + 2 := by
      dsimp [zseq]
      rw [mul_div_cancel_left₀ _ hr₀_pos.ne']
      ring_nf
      rw [inv_inv]
    rwa [hsimp] at hlow
  have hn_ge : (Nat.ceil (max L 0) + 1 : ℕ) ≤ n := le_max_right _ _
  have hL_le : L ≤ (Nat.ceil (max L 0) : ℝ) :=
    (le_max_left L 0).trans (Nat.le_ceil (max L 0))
  have hn_cast : (Nat.ceil (max L 0) : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast hn_ge
  linarith

/-- The smallest positive real root of the simplified denominator polynomial equals `2^{-C_f}`
(`writeup.tex:153, 166`). -/
theorem algorithm1Root_eq_inv_two_rpow_capacity {k b : ℕ}
    (f : KMer k → Fin b) (hk : 1 ≤ k) :
    algorithm1Root f = ((2 : ℝ) ^ capacity f)⁻¹ := by
  let r₀ : ℝ := ((2 : ℝ) ^ capacity f)⁻¹
  let S : Set ℝ := { r : ℝ | 0 < r ∧ (algorithm1ReducedDenom f).eval r = 0 }
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hr₀_mem : r₀ ∈ S := ⟨hr₀_pos, algorithm1ReducedDenom_eval_inv_two_rpow_capacity f hk⟩
  have hlb : ∀ r ∈ S, r₀ ≤ r := by
    rintro r ⟨hr_pos, hr_root⟩
    by_contra! hlt
    exact algorithm1ReducedDenom_eval_ne_zero_of_lt f hk hr_pos.le hlt hr_root
  exact le_antisymm (csInf_le ⟨r₀, hlb⟩ hr₀_mem) (le_csInf ⟨r₀, hr₀_mem⟩ hlb)

/-- The root computed by Algorithm 1 coincides with the smallest positive singularity of `g_f(z)`
(`writeup.tex:153, 166`). -/
theorem algorithm1Root_eq_smallestPosSingularity {k b : ℕ}
    (f : KMer k → Fin b) (hk : 1 ≤ k) :
    algorithm1Root f = smallestPosSingularity f := by
  rw [algorithm1Root_eq_inv_two_rpow_capacity f hk, smallestPosSingularity_eq]

/-- **Theorem 2 (`writeup.tex:158-172`)**:
Given a mapping `f : {A, C, G, T}^k → {0, 1, …, b-1}` (with `1 ≤ k`), Algorithm 1 computes the
channel capacity `C_f = capacity f`. -/
theorem algorithm1Output_eq_capacity {k b : ℕ} (f : KMer k → Fin b) (hk : 1 ≤ k) :
    algorithm1Output f = capacity f := by
  rw [algorithm1Output, algorithm1Root_eq_inv_two_rpow_capacity f hk, one_div, inv_inv,
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- Full limit derivation of Theorem 2 (`writeup.tex:167-171`): for `1 ≤ k`, the normalized
log-count of strings of length `n - k + 1` accepted by the subset-construction DFA `nanoporeDFA f`
converges as `n → ∞` to `algorithm1Output f = log₂ (1 / r) = C_f`. -/
theorem tendsto_dfaAcceptedCount_nanoporeDFA_algorithm1Output {k b : ℕ}
    (f : KMer k → Fin b) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
        Real.logb 2 (dfaAcceptedCount (nanoporeDFA f) (n - k + 1) : ℝ) / (n : ℝ))
      atTop (𝓝 (algorithm1Output f)) := by
  simp_rw [dfaAcceptedCount_nanoporeDFA f hk, algorithm1Output_eq_capacity f hk]
  exact tendsto_capacity f

/-! ## 6. Concrete Non-Vacuity Verification of Algorithm 1 -/

/-- Non-vacuity check (`k = 1, b = 1`): for the constant map `KMer 1 → Fin 1`, Algorithm 1 finds
smallest positive denominator root `r = 1` and returns capacity `0`. -/
theorem algorithm1Output_constMap_one :
    let f : KMer 1 → Fin 1 := fun _ => 0
    algorithm1Output f = 0 ∧ algorithm1Root f = 1 := by
  intro f
  have hcap : capacity f = 0 := by
    have hall : ∀ m : ℕ, ∀ c : Readout 1 m, c ∈ achievableReadoutsOfLen f m := by
      intro m c
      rw [mem_achievableReadoutsOfLen_iff]
      refine ⟨fun _ => .A, ?_⟩
      funext i
      exact Subsingleton.elim _ _
    have h := capacity_eq_logb_of_every_readout_achievable f hall
    simpa using h
  refine ⟨?_, ?_⟩
  · rw [algorithm1Output_eq_capacity f le_rfl, hcap]
  · rw [algorithm1Root_eq_inv_two_rpow_capacity f le_rfl, hcap]
    norm_num

/-- Non-vacuity check (`k = 1, b = 2`): for the balanced half-alphabet map sending `{A, C} ↦ 0` and
`{G, T} ↦ 1`, Algorithm 1 finds smallest positive denominator root `r = 1/2` and returns capacity
`1`. -/
theorem algorithm1Output_halfBaseMap_one :
    let f : KMer 1 → Fin 2 := fun w => if w 0 = .A ∨ w 0 = .C then 0 else 1
    algorithm1Output f = 1 ∧ algorithm1Root f = 2⁻¹ := by
  intro f
  have hcap : capacity f = 1 := by
    have hall : ∀ m : ℕ, ∀ c : Readout 2 m, c ∈ achievableReadoutsOfLen f m := by
      intro m c
      rw [mem_achievableReadoutsOfLen_iff]
      refine ⟨fun idx => if c ⟨idx.1, by omega⟩ = 0 then .A else .G, ?_⟩
      funext i
      simp only [fevalOfLen_apply, f]
      by_cases hi : c i = 0
      · simp [hi]
      · have h1 : c i = 1 := by omega
        simp [h1]
    have h := capacity_eq_logb_of_every_readout_achievable f hall
    rw [h, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [algorithm1Output_eq_capacity f le_rfl, hcap]
  · rw [algorithm1Root_eq_inv_two_rpow_capacity f le_rfl, hcap]
    norm_num

end Papers.arxiv_2102_01839
