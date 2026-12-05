module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brindle, "Proving dualities for
   qMZVs with connected sums", arXiv:2111.00058, https://arxiv.org/abs/2111.00058. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_00058.ConnectedSum

/-!
# Transport Relations for Connected Sums

This module formalizes the telescoping identity, Theorem `thm: transport rel` (`T1` and `T2`),
the block transport equation `cs-szdual-eq`, Corollary `cs-dagger`, and the concrete step-by-step
Example from Section 3 of Benjamin Brindle's *Proving dualities for $q$MZVs with connected sums*
(`arXiv:2111.00058`):

1. **Telescoping ratio** (`connRatio`, `connRatio_sub_step`, `hasSum_connRatio_telescoping`):
   $$\sum_{a > m} \frac{1}{1 - q^a x}
     \frac{q^{a n} f_q(a; x) f_q(n; x)}{f_q(a + n; x)}
     = \frac{q^n}{1 - q^n} \frac{q^{m n} f_q(m; x) f_q(n; x)}{f_q(m + n; x)}.$$
2. **Transport relations** (`connectedSum_transport_zero_cons`,
   `connectedSum_transport_succ_cons`):
   - `T1`: $Z_q((0, \mathbf{k}); (\ell_1, \boldsymbol{\ell}'); x) =
     Z_q(\mathbf{k}; (\ell_1 + 1, \boldsymbol{\ell}'); x)$.
   - `T2`: $Z_q((k_1 + 1, \mathbf{k}'); \boldsymbol{\ell}; x) =
     Z_q((k_1, \mathbf{k}'); (0, \boldsymbol{\ell}); x)$.
3. **Block transport and Corollary `cs-dagger`** (`connectedSum_block_transport`,
   `connectedSum_szDual_append`, `connectedSum_nil_right_eq_nil_left_szDual`):
   $Z_q(\mathbf{k}; \varnothing; x) = Z_q(\varnothing; \mathbf{k}^\dagger; x)$ for every
   SZ-admissible $\mathbf{k}$.
4. **Concrete Example**: $Z_q([1, 0]; \varnothing; x) = Z_q([0, 0]; [0]; x) =
   Z_q([0]; [1]; x) = Z_q(\varnothing; [2]; x)$ and $\zeta_q^{\mathrm{SZ}}(1, 0) =
   \zeta_q^{\mathrm{SZ}}(2)$.

## Main declarations

- `Papers.arxiv_2111_00058.connRatio`, `Papers.arxiv_2111_00058.hasSum_connRatio_telescoping`
- `Papers.arxiv_2111_00058.strictAntiConsEquiv`,
  `Papers.arxiv_2111_00058.prodStrictAntiConsEquiv`
- `Papers.arxiv_2111_00058.connectedSum_transport_zero_cons`,
  `Papers.arxiv_2111_00058.connectedSum_transport_succ_cons`
- `Papers.arxiv_2111_00058.connectedSum_block_transport`,
  `Papers.arxiv_2111_00058.connectedSum_szDual_append`,
  `Papers.arxiv_2111_00058.connectedSum_nil_right_eq_nil_left_szDual`
- `Papers.arxiv_2111_00058.example_connectedSum_one_zero`,
  `Papers.arxiv_2111_00058.example_schlesingerZudilin_one_zero`
-/

public section

namespace Papers.arxiv_2111_00058

open Filter Finset MultipleZeta TauCeti
open scoped Topology

/-! ### Telescoping Identity -/

/-- Connecting factor $\frac{q^{a n} f_q(a; x) f_q(n; x)}{f_q(a + n; x)}$ occurring in the
connected sum and its telescoping transport proof. -/
noncomputable def connRatio (q x : ℝ) (a n : ℕ) : ℝ :=
  q ^ (a * n) * qPochhammer (q * x) q a * qPochhammer (q * x) q n /
    qPochhammer (q * x) q (a + n)

/-- Definitional expansion of `connRatio`. -/
theorem connRatio_def (q x : ℝ) (a n : ℕ) :
    connRatio q x a n =
      q ^ (a * n) * qPochhammer (q * x) q a * qPochhammer (q * x) q n /
        qPochhammer (q * x) q (a + n) := by
  unfold connRatio
  rfl

/-- Nonnegativity of `connRatio` for `0 < q < 1` and `|x| < 1`. -/
theorem connRatio_nonneg {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1) (a n : ℕ) :
    0 ≤ connRatio q x a n := by
  rw [connRatio_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq0.le _)
    (qPochhammer_mul_pos hq0 hq1 hx a).le) (qPochhammer_mul_pos hq0 hq1 hx n).le)
    (qPochhammer_mul_pos hq0 hq1 hx (a + n)).le

/-- Single-step telescoping identity:
$$\frac{q^n}{1 - q^n}\bigl(\mathrm{connRatio}(a, n) - \mathrm{connRatio}(a + 1, n)\bigr)
  = \frac{1}{1 - q^{a+1} x}\,\mathrm{connRatio}(a + 1, n).$$ -/
theorem connRatio_sub_step {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    (q ^ n / (1 - q ^ n)) * (connRatio q x a n - connRatio q x (a + 1) n) =
      (1 - q ^ (a + 1) * x)⁻¹ * connRatio q x (a + 1) n := by
  have h1qn : 1 - q ^ n ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
  have h1qa : 1 - q ^ (a + 1) * x ≠ 0 :=
    ((one_sub_mul_abs_pos hq0 hq1 hx).trans_le
      (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (Nat.succ_pos _))).ne'
  have h1qan : 1 - q ^ (a + 1 + n) * x ≠ 0 :=
    ((one_sub_mul_abs_pos hq0 hq1 hx).trans_le
      (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (by omega))).ne'
  have hPan : qPochhammer (q * x) q (a + n) ≠ 0 := (qPochhammer_mul_pos hq0 hq1 hx _).ne'
  have hPa_succ : qPochhammer (q * x) q (a + 1) =
      qPochhammer (q * x) q a * (1 - q ^ (a + 1) * x) := by
    rw [qPochhammer_succ, show q * x * q ^ a = q ^ (a + 1) * x by rw [pow_succ]; ring]
  have hPan_succ : qPochhammer (q * x) q (a + 1 + n) =
      qPochhammer (q * x) q (a + n) * (1 - q ^ (a + 1 + n) * x) := by
    rw [show a + 1 + n = (a + n) + 1 by omega, qPochhammer_succ,
      show q * x * q ^ (a + n) = q ^ (a + n + 1) * x by rw [pow_succ]; ring,
      show a + n + 1 = a + 1 + n by omega]
  have hqpow1 : q ^ ((a + 1) * n) = q ^ (a * n) * q ^ n := by
    rw [Nat.add_mul, one_mul, pow_add]
  have hstep : connRatio q x (a + 1) n =
      (q ^ n * (1 - q ^ (a + 1) * x) / (1 - q ^ (a + 1 + n) * x)) * connRatio q x a n := by
    rw [connRatio_def, connRatio_def, hPa_succ, hPan_succ, hqpow1]
    set u := 1 - q ^ (a + 1) * x
    set v := 1 - q ^ (a + 1 + n) * x
    field_simp [h1qa, h1qan, hPan]
  rw [hstep]
  have hqpow2 : q ^ n * (1 - q ^ (a + 1) * x) = q ^ n - q ^ (a + 1 + n) * x := by
    rw [show a + 1 + n = (a + 1) + n by omega, pow_add]
    ring
  set R := connRatio q x a n
  set u := 1 - q ^ (a + 1) * x
  set v := 1 - q ^ (a + 1 + n) * x
  have hsub : v - q ^ n * u = 1 - q ^ n := by
    dsimp only [u, v]
    rw [hqpow2]
    ring
  calc
    (q ^ n / (1 - q ^ n)) * (R - (q ^ n * u / v) * R)
        = (q ^ n / (1 - q ^ n)) * ((v - q ^ n * u) / v) * R := by
          field_simp [h1qn, h1qan]
    _ = (q ^ n / (1 - q ^ n)) * ((1 - q ^ n) / v) * R := by rw [hsub]
    _ = u⁻¹ * ((q ^ n * u / v) * R) := by
          field_simp [h1qn, h1qa, h1qan]

/-- Infinite telescoping sum identity for `n ≥ 1`, `0 < q < 1`, and `|x| < 1`:
$$\sum_{j=0}^\infty \frac{1}{1 - q^{m + 1 + j} x}\,\mathrm{connRatio}(m + 1 + j, n)
  = \frac{q^n}{1 - q^n}\,\mathrm{connRatio}(m, n).$$ -/
theorem hasSum_connRatio_telescoping {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    HasSum
      (fun j : ℕ ↦ (1 - q ^ (m + 1 + j) * x)⁻¹ * connRatio q x (m + 1 + j) n)
      ((q ^ n / (1 - q ^ n)) * connRatio q x m n) := by
  have hf_nn : ∀ j : ℕ,
      0 ≤ (1 - q ^ (m + 1 + j) * x)⁻¹ * connRatio q x (m + 1 + j) n := fun j ↦ by
    have h1q : 0 < 1 - q ^ (m + 1 + j) * x :=
      (one_sub_mul_abs_pos hq0 hq1 hx).trans_le
        (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (by omega))
    exact mul_nonneg (inv_nonneg.mpr h1q.le) (connRatio_nonneg hq0 hq1 hx _ _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hf_nn]
  have hpart : ∀ N : ℕ,
      (∑ j ∈ Finset.range N,
        (1 - q ^ (m + 1 + j) * x)⁻¹ * connRatio q x (m + 1 + j) n) =
      (q ^ n / (1 - q ^ n)) * (connRatio q x m n - connRatio q x (m + N) n) := fun N ↦ by
    have hrew : ∀ j : ℕ,
        (1 - q ^ (m + 1 + j) * x)⁻¹ * connRatio q x (m + 1 + j) n =
          (q ^ n / (1 - q ^ n)) * (connRatio q x (m + j) n - connRatio q x (m + j + 1) n) :=
      fun j ↦ by
        rw [show m + 1 + j = (m + j) + 1 by omega]
        exact (connRatio_sub_step hq0 hq1 hx hn (m + j)).symm
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    have htel := Finset.sum_range_sub' (fun j : ℕ ↦ connRatio q x (m + j) n) N
    simpa [add_zero, add_assoc] using htel
  simp_rw [hpart]
  have htail : Tendsto (fun N : ℕ ↦ connRatio q x (m + N) n) atTop (𝓝 0) := by
    have hupper : Tendsto (fun N : ℕ ↦ (q ^ n) ^ (m + N) * Real.exp (q / (1 - q)))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun N : ℕ ↦ (q ^ n) ^ (m + N)) atTop (𝓝 0) := by
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq0.le n)
          (pow_lt_one₀ hq0.le hq1 (by omega))).comp (tendsto_add_atTop_nat m)
        exact h0.congr fun N ↦ by dsimp only [Function.comp_apply]; rw [add_comm]
      simpa using hpow.mul_const (Real.exp (q / (1 - q)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun N ↦ connRatio_nonneg hq0 hq1 hx (m + N) n) (fun N ↦ ?_)
    rw [connRatio_def, mul_assoc (q ^ ((m + N) * n)), mul_div_assoc, pow_mul']
    exact mul_le_mul_of_nonneg_left (qPochhammer_conn_ratio_le hq0 hq1 hx (m + N) n)
      (pow_nonneg (pow_nonneg hq0.le n) _)
  simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub htail)

/-! ### Decomposition Equivalence for Strictly Antitone Tuples -/

private lemma strictAnti_cons_of_strictAntiHead {r : ℕ}
    (m : {m : Fin r → ℕ // StrictAnti m}) (j : ℕ) :
    StrictAnti (Fin.cons (strictAntiHead m + j) m.1) := by
  intro a b hab
  revert hab
  refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro hab
  · exact (lt_irrefl _ hab).elim
  · simp only [Fin.cons_zero, Fin.cons_succ]
    cases r with
    | zero => exact b'.elim0
    | succ r' =>
      rw [strictAntiHead_succ]
      have hle : m.1 b' ≤ m.1 0 := m.2.antitone (Fin.zero_le b')
      omega
  · exact (not_lt_of_gt (Fin.succ_pos a') hab).elim
  · simp only [Fin.cons_succ]
    exact m.2 (Fin.succ_lt_succ_iff.mp hab)

private lemma strictAntiHead_le_head {r : ℕ} (m' : {m' : Fin (r + 1) → ℕ // StrictAnti m'}) :
    strictAntiHead (⟨fun i : Fin r ↦ m'.1 i.succ,
      fun _ _ h ↦ m'.2 (Fin.succ_lt_succ_iff.mpr h)⟩ :
      {m : Fin r → ℕ // StrictAnti m}) ≤ m'.1 0 := by
  cases r with
  | zero => simp [strictAntiHead_zero]
  | succ r' =>
    rw [strictAntiHead_succ]
    have hlt : m'.1 (Fin.succ 0) < m'.1 0 := m'.2 (Fin.succ_pos 0)
    exact Nat.succ_le_of_lt hlt

/-- Equivalence decomposing a nonempty strictly decreasing tuple $m' : \mathrm{Fin}(r + 1) \to
\mathbb{N}$ into its strictly decreasing tail $m : \mathrm{Fin}\,r \to \mathbb{N}$ and the gap
$j = m'_0 - \mathrm{strictAntiHead}(m)$ above the tail's leading index. -/
def strictAntiConsEquiv (r : ℕ) :
    {m' : Fin (r + 1) → ℕ // StrictAnti m'} ≃
      Σ _ : {m : Fin r → ℕ // StrictAnti m}, ℕ where
  toFun m' :=
    let tail : {m : Fin r → ℕ // StrictAnti m} :=
      ⟨fun i ↦ m'.1 i.succ, fun _ _ hij ↦ m'.2 (Fin.succ_lt_succ_iff.mpr hij)⟩
    ⟨tail, m'.1 0 - strictAntiHead tail⟩
  invFun p := ⟨Fin.cons (strictAntiHead p.1 + p.2) p.1.1,
    strictAnti_cons_of_strictAntiHead p.1 p.2⟩
  left_inv m' := by
    apply Subtype.ext
    ext i
    revert i
    refine Fin.cases ?_ (fun _ ↦ rfl)
    exact Nat.add_sub_of_le (strictAntiHead_le_head m')
  right_inv p := by
    rcases p with ⟨m, j⟩
    exact Sigma.ext (Subtype.ext (funext fun _ ↦ rfl)) (heq_of_eq (Nat.add_sub_cancel_left _ _))

/-- Evaluating the inverse of `strictAntiConsEquiv` at index `0` returns `strictAntiHead m + j`. -/
@[simp]
theorem strictAntiConsEquiv_symm_apply_zero (r : ℕ)
    (m : {m : Fin r → ℕ // StrictAnti m}) (j : ℕ) :
    ((strictAntiConsEquiv r).symm ⟨m, j⟩).1 0 = strictAntiHead m + j := by
  unfold strictAntiConsEquiv
  rfl

/-- Evaluating the inverse of `strictAntiConsEquiv` at `i.succ` returns `m.1 i`. -/
@[simp]
theorem strictAntiConsEquiv_symm_apply_succ (r : ℕ)
    (m : {m : Fin r → ℕ // StrictAnti m}) (j : ℕ) (i : Fin r) :
    ((strictAntiConsEquiv r).symm ⟨m, j⟩).1 i.succ = m.1 i := by
  unfold strictAntiConsEquiv
  rfl

/-- Leading index of `(strictAntiConsEquiv r).symm ⟨m, j⟩` equals `strictAntiHead m + 1 + j`. -/
theorem strictAntiHead_strictAntiConsEquiv_symm (r : ℕ)
    (m : {m : Fin r → ℕ // StrictAnti m}) (j : ℕ) :
    strictAntiHead ((strictAntiConsEquiv r).symm ⟨m, j⟩) = strictAntiHead m + 1 + j := by
  rw [strictAntiHead_succ, strictAntiConsEquiv_symm_apply_zero]
  omega

/-- Product-level equivalence factoring the leading index gap `j : ℕ` out of pairs
`(m', n)` with `m' : Fin (r + 1) → ℕ` strictly decreasing. -/
def prodStrictAntiConsEquiv (r s : ℕ) :
    {m' : Fin (r + 1) → ℕ // StrictAnti m'} × {n : Fin s → ℕ // StrictAnti n} ≃
      Σ _ : {m : Fin r → ℕ // StrictAnti m} × {n : Fin s → ℕ // StrictAnti n}, ℕ where
  toFun pn := ⟨((strictAntiConsEquiv r pn.1).1, pn.2), (strictAntiConsEquiv r pn.1).2⟩
  invFun z := ((strictAntiConsEquiv r).symm ⟨z.1.1, z.2⟩, z.1.2)
  left_inv pn := Prod.ext ((strictAntiConsEquiv r).left_inv pn.1) rfl
  right_inv z := by
    rcases z with ⟨⟨m, n⟩, j⟩
    have hr := (strictAntiConsEquiv r).right_inv ⟨m, j⟩
    exact Sigma.ext (Prod.ext (congrArg Sigma.fst hr) rfl) (heq_of_eq (by
      have hj : (strictAntiConsEquiv r ((strictAntiConsEquiv r).symm ⟨m, j⟩)).2 = j := by
        simp [strictAntiConsEquiv]
      exact hj))

/-- First component of `(prodStrictAntiConsEquiv r s).symm ⟨(m, n), j⟩` is
`(strictAntiConsEquiv r).symm ⟨m, j⟩`. -/
@[simp]
theorem prodStrictAntiConsEquiv_symm_fst (r s : ℕ)
    (m : {m : Fin r → ℕ // StrictAnti m}) (n : {n : Fin s → ℕ // StrictAnti n}) (j : ℕ) :
    ((prodStrictAntiConsEquiv r s).symm ⟨(m, n), j⟩).1 = (strictAntiConsEquiv r).symm ⟨m, j⟩ := by
  unfold prodStrictAntiConsEquiv
  rfl

/-- Second component of `(prodStrictAntiConsEquiv r s).symm ⟨(m, n), j⟩` is `n`. -/
@[simp]
theorem prodStrictAntiConsEquiv_symm_snd (r s : ℕ)
    (m : {m : Fin r → ℕ // StrictAnti m}) (n : {n : Fin s → ℕ // StrictAnti n}) (j : ℕ) :
    ((prodStrictAntiConsEquiv r s).symm ⟨(m, n), j⟩).2 = n := by
  unfold prodStrictAntiConsEquiv
  rfl

/-! ### Theorem `thm: transport rel` (`T1` and `T2`) -/

/-- **Theorem `thm: transport rel` (`T1`)**: for `0 < q < 1`, `|x| < 1`, any `k : List ℕ`, and
any nonempty second list `l₁ :: ls` ($s > 0$),
$$Z_q((0, k_1, \dots, k_r); (\ell_1, \dots, \ell_s); x)
  = Z_q((k_1, \dots, k_r); (\ell_1 + 1, \ell_2, \dots, \ell_s); x).$$ -/
theorem connectedSum_transport_zero_cons {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    (k : List ℕ) (l₁ : ℕ) (ls : List ℕ) :
    connectedSum q (0 :: k) (l₁ :: ls) x = connectedSum q k ((l₁ + 1) :: ls) x := by
  rw [connectedSum_def, connectedSum_def]
  let e := prodStrictAntiConsEquiv k.length (ls.length + 1)
  have hsum_lhs : Summable (connectedSumTerm q (0 :: k) (l₁ :: ls) x) :=
    summable_connectedSumTerm_of_nonempty hq0 hq1 hx (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _)
  have hsum_sig : Summable fun z :
      Σ _ : {m : Fin k.length → ℕ // StrictAnti m} ×
            {n : Fin (ls.length + 1) → ℕ // StrictAnti n}, ℕ ↦
      connectedSumTerm q (0 :: k) (l₁ :: ls) x (e.symm z) :=
    e.symm.summable_iff.mpr hsum_lhs
  have hfib : ∀ p : {m : Fin k.length → ℕ // StrictAnti m} ×
      {n : Fin (ls.length + 1) → ℕ // StrictAnti n},
      Summable fun j : ℕ ↦ connectedSumTerm q (0 :: k) (l₁ :: ls) x (e.symm ⟨p, j⟩) := fun p ↦
    hsum_sig.comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  dsimp only [List.length_cons]
  rw [← e.symm.tsum_eq, hsum_sig.tsum_sigma' hfib]
  refine tsum_congr fun p ↦ ?_
  rcases p with ⟨m, n⟩
  let A : ℝ := ∏ i : Fin k.length,
    q ^ ((m.1 i + 1) * k[i]) / ((1 - q ^ (m.1 i + 1) * x) * (1 - q ^ (m.1 i + 1)) ^ k[i])
  let B : ℝ := ∏ j_idx : Fin (l₁ :: ls).length,
    q ^ ((n.1 j_idx + 1) * (l₁ :: ls)[j_idx]) /
      ((1 - q ^ (n.1 j_idx + 1) * x) * (1 - q ^ (n.1 j_idx + 1)) ^ (l₁ :: ls)[j_idx])
  have hterm : ∀ j : ℕ, connectedSumTerm q (0 :: k) (l₁ :: ls) x (e.symm ⟨(m, n), j⟩) =
      (A * B) * ((1 - q ^ (strictAntiHead m + 1 + j) * x)⁻¹ *
        connRatio q x (strictAntiHead m + 1 + j) (strictAntiHead n)) := fun j ↦ by
    rw [connectedSumTerm_def, prodStrictAntiConsEquiv_symm_fst,
      prodStrictAntiConsEquiv_symm_snd]
    dsimp only [A, B, List.length_cons]
    rw [Fin.prod_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, strictAntiConsEquiv_symm_apply_zero,
      strictAntiConsEquiv_symm_apply_succ, strictAntiHead_strictAntiConsEquiv_symm,
      mul_zero, pow_zero, mul_one, one_div]
    rw [show strictAntiHead m + j + 1 = strictAntiHead m + 1 + j by omega, connRatio_def]
    ring
  simp_rw [hterm, tsum_mul_left]
  have htel := (hasSum_connRatio_telescoping hq0 hq1 hx (one_le_strictAntiHead n)
    (strictAntiHead m)).tsum_eq
  rw [htel, connRatio_def, connectedSumTerm_def]
  have hB_eq : B * (q ^ strictAntiHead n / (1 - q ^ strictAntiHead n)) =
      ∏ j_idx : Fin ((l₁ + 1) :: ls).length,
        q ^ ((n.1 j_idx + 1) * ((l₁ + 1) :: ls)[j_idx]) /
          ((1 - q ^ (n.1 j_idx + 1) * x) *
            (1 - q ^ (n.1 j_idx + 1)) ^ ((l₁ + 1) :: ls)[j_idx]) := by
    dsimp only [B, List.length_cons]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_comm (q ^ _ / _ * _), ← mul_assoc]
    congr 1
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, strictAntiHead_succ]
    have hpow_num : q ^ ((n.1 0 + 1) * (l₁ + 1)) =
        q ^ (n.1 0 + 1) * q ^ ((n.1 0 + 1) * l₁) := by
      rw [Nat.mul_add, mul_one, pow_add]; ring
    have hpow_den : (1 - q ^ (n.1 0 + 1)) ^ (l₁ + 1) =
        (1 - q ^ (n.1 0 + 1)) * (1 - q ^ (n.1 0 + 1)) ^ l₁ := by
      rw [pow_succ']
    rw [hpow_num, hpow_den, div_mul_div_comm]
    congr 1
    ring
  calc
    A * B * (q ^ strictAntiHead n / (1 - q ^ strictAntiHead n) *
        (q ^ (strictAntiHead m * strictAntiHead n) *
          qPochhammer (q * x) q (strictAntiHead m) *
          qPochhammer (q * x) q (strictAntiHead n) /
          qPochhammer (q * x) q (strictAntiHead m + strictAntiHead n)))
        = A * (B * (q ^ strictAntiHead n / (1 - q ^ strictAntiHead n))) *
            (q ^ (strictAntiHead m * strictAntiHead n) *
              qPochhammer (q * x) q (strictAntiHead m) *
              qPochhammer (q * x) q (strictAntiHead n) /
              qPochhammer (q * x) q (strictAntiHead m + strictAntiHead n)) := by ring
    _ = A * (∏ j_idx : Fin ((l₁ + 1) :: ls).length,
            q ^ ((n.1 j_idx + 1) * ((l₁ + 1) :: ls)[j_idx]) /
              ((1 - q ^ (n.1 j_idx + 1) * x) *
                (1 - q ^ (n.1 j_idx + 1)) ^ ((l₁ + 1) :: ls)[j_idx])) *
          (q ^ (strictAntiHead m * strictAntiHead n) *
            qPochhammer (q * x) q (strictAntiHead m) *
            qPochhammer (q * x) q (strictAntiHead n) /
            qPochhammer (q * x) q (strictAntiHead m + strictAntiHead n)) := by rw [hB_eq]

/-- **Theorem `thm: transport rel` (`T2`)**: for `0 < q < 1`, `|x| < 1`, any nonempty first list
`(k₁ + 1) :: ks` ($r > 0$), and any `l : List ℕ`,
$$Z_q((k_1 + 1, k_2, \dots, k_r); \boldsymbol{\ell}; x)
  = Z_q((k_1, k_2, \dots, k_r); (0, \boldsymbol{\ell}); x).$$ -/
theorem connectedSum_transport_succ_cons {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    (k₁ : ℕ) (ks l : List ℕ) :
    connectedSum q ((k₁ + 1) :: ks) l x = connectedSum q (k₁ :: ks) (0 :: l) x := by
  rw [connectedSum_comm, ← connectedSum_transport_zero_cons hq0 hq1 hx l k₁ ks,
    connectedSum_comm]

/-! ### Block Transport, Corollary `cs-dagger`, and Concrete Example -/

private lemma connectedSum_add_left_transport {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : |x| < 1) (a b : ℕ) (tail l : List ℕ) :
    connectedSum q ((a + b) :: tail) l x =
      connectedSum q (b :: tail) (List.replicate a 0 ++ l) x := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    rw [show (a + 1) + b = (a + b) + 1 by omega,
      connectedSum_transport_succ_cons hq0 hq1 hx (a + b) tail l,
      ih (0 :: l), List.replicate_succ', List.append_assoc]
    rfl

private lemma connectedSum_replicate_zero_left_transport {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : |x| < 1) (d : ℕ) (rest : List ℕ) (head : ℕ) (tail : List ℕ) :
    connectedSum q (List.replicate d 0 ++ rest) (head :: tail) x =
      connectedSum q rest ((head + d) :: tail) x := by
  induction d generalizing head with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append,
      connectedSum_transport_zero_cons hq0 hq1 hx (List.replicate d 0 ++ rest) head tail,
      ih (head + 1)]
    congr 2
    omega

/-- Block transport identity (Eq. `cs-szdual-eq` in `main.tex`): for `k ≥ 1`, `d ≥ 0`, and
arbitrary `rest, l : List ℕ`,
$$Z_q\bigl((k, \{0\}^d) \mathbin{\Vert} \mathbf{k}; \boldsymbol{\ell}; x\bigr)
  = Z_q\bigl((\{0\}^{d+1}) \mathbin{\Vert} \mathbf{k}; (\{0\}^k) \mathbin{\Vert}
    \boldsymbol{\ell}; x\bigr)
  = Z_q\bigl(\mathbf{k}; (d + 1, \{0\}^{k - 1}) \mathbin{\Vert} \boldsymbol{\ell}; x\bigr).$$ -/
theorem connectedSum_block_transport {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (rest l : List ℕ) :
    connectedSum q (k :: List.replicate d 0 ++ rest) l x =
        connectedSum q (List.replicate (d + 1) 0 ++ rest) (List.replicate k 0 ++ l) x ∧
      connectedSum q (List.replicate (d + 1) 0 ++ rest) (List.replicate k 0 ++ l) x =
        connectedSum q rest ((d + 1) :: List.replicate (k - 1) 0 ++ l) x := by
  have h1 : connectedSum q (k :: List.replicate d 0 ++ rest) l x =
      connectedSum q (List.replicate (d + 1) 0 ++ rest) (List.replicate k 0 ++ l) x := by
    have h0 := connectedSum_add_left_transport hq0 hq1 hx k 0 (List.replicate d 0 ++ rest) l
    simpa [List.cons_append, add_zero, List.replicate_succ] using h0
  refine ⟨h1, ?_⟩
  rw [show List.replicate k 0 = 0 :: List.replicate (k - 1) 0 by
    cases k with
    | zero => omega
    | succ k' => simp [List.replicate_succ]]
  rw [List.cons_append,
    connectedSum_replicate_zero_left_transport hq0 hq1 hx (d + 1) rest 0
      (List.replicate (k - 1) 0 ++ l),
    zero_add, List.cons_append]

private lemma takeWhile_eq_zero_append_local (l : List ℕ) :
    List.replicate (l.takeWhile (· == 0)).length 0 ++
      l.drop (l.takeWhile (· == 0)).length = l := by
  induction l with
  | nil => simp
  | cons u us ihu =>
    by_cases hu : u == 0
    · have hu0 : u = 0 := beq_iff_eq.mp hu
      subst hu0
      simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        List.replicate_succ, List.cons_append, List.drop_succ_cons, List.cons.injEq, true_and]
      exact ihu
    · simp [hu]

private lemma isSZAdmissible_drop_takeWhile_zero_local (l : List ℕ) :
    IsSZAdmissible (l.drop (l.takeWhile (· == 0)).length) := by
  induction l with
  | nil => simp
  | cons u us ihu =>
    by_cases hu : u == 0
    · simpa only [List.takeWhile_cons, hu, ↓reduceIte, List.length_cons,
        List.drop_succ_cons] using ihu
    · simp only [List.takeWhile_cons, hu, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.drop_zero, isSZAdmissible_cons]
      have hu0 : u ≠ 0 := fun h ↦ hu (beq_iff_eq.mpr h)
      omega

/-- Inductive form of Corollary `cs-dagger`: for every SZ-admissible prefix `a` and arbitrary
lists `rest, l : List ℕ`,
$$Z_q(a \mathbin{\Vert} \mathrm{rest}; \ell; x)
  = Z_q(\mathrm{rest}; a^\dagger \mathbin{\Vert} \ell; x).$$ -/
theorem connectedSum_szDual_append {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    {a : List ℕ} (ha : IsSZAdmissible a) (rest l : List ℕ) :
    connectedSum q (a ++ rest) l x = connectedSum q rest (szDual a ++ l) x := by
  suffices h : ∀ n : ℕ, ∀ a : List ℕ, a.length ≤ n → IsSZAdmissible a →
      ∀ rest l : List ℕ,
        connectedSum q (a ++ rest) l x = connectedSum q rest (szDual a ++ l) x from
    h a.length a le_rfl ha rest l
  intro n
  induction n with
  | zero =>
    intro a hlen _ rest l
    cases a with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro a hlen ha rest l
    cases a with
    | nil => simp
    | cons k₁ tail =>
      have hk₁ : 1 ≤ k₁ := (isSZAdmissible_cons k₁ tail).mp ha
      let d := (tail.takeWhile (· == 0)).length
      let rtail := tail.drop d
      have htail_eq : tail = List.replicate d 0 ++ rtail :=
        (takeWhile_eq_zero_append_local tail).symm
      have hrtail : IsSZAdmissible rtail := isSZAdmissible_drop_takeWhile_zero_local tail
      have hrtail_len : rtail.length ≤ n := by
        simp only [List.length_cons] at hlen
        simp only [rtail, List.length_drop]
        omega
      have ha_eq : k₁ :: tail = k₁ :: List.replicate d 0 ++ rtail := by
        rw [List.cons_append, ← htail_eq]
      rw [ha_eq, szDual_cons_block k₁ d hrtail, List.append_assoc, List.append_assoc]
      have hblk := connectedSum_block_transport hq0 hq1 hx hk₁ d (rtail ++ rest) l
      rw [hblk.1.trans hblk.2]
      exact ih rtail hrtail_len hrtail rest (((d + 1) :: List.replicate (k₁ - 1) 0) ++ l)

/-- **Corollary `cs-dagger`**: for every SZ-admissible index $\mathbf{k}$, `0 < q < 1`, and
$|x| < 1$,
$$Z_q(\mathbf{k}; \varnothing; x) = Z_q(\varnothing; \mathbf{k}^\dagger; x).$$ -/
theorem connectedSum_nil_right_eq_nil_left_szDual {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : |x| < 1) {k : List ℕ} (hk : IsSZAdmissible k) :
    connectedSum q k [] x = connectedSum q [] (szDual k) x := by
  simpa using connectedSum_szDual_append hq0 hq1 hx hk [] []

/-- **Example** (`main.tex:498-504`): step-by-step connected-sum chain showing
$$Z_q((1, 0); \varnothing; x) = Z_q((0, 0); (0); x) = Z_q((0); (1); x) =
  Z_q(\varnothing; (2); x)$$
together with $(1, 0)^\dagger = (2)$ and $(2, 1)^\vee = (3)$. -/
theorem example_connectedSum_one_zero {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1) :
    connectedSum q [1, 0] [] x = connectedSum q [0, 0] [0] x ∧
      connectedSum q [0, 0] [0] x = connectedSum q [0] [1] x ∧
      connectedSum q [0] [1] x = connectedSum q [] [2] x ∧
      szDual [1, 0] = [2] ∧ mzvDual [2, 1] = [3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact connectedSum_transport_succ_cons hq0 hq1 hx 0 [0] []
  · exact connectedSum_transport_zero_cons hq0 hq1 hx [0] 0 []
  · exact connectedSum_transport_zero_cons hq0 hq1 hx [] 1 []
  · simpa using szDual_block 1 1
  · have hnil : IsAdmissible ([] : List ℕ) := isAdmissible_nil
    simpa using mzvDual_cons_block 0 1 hnil

/-- Concrete Example deduction for Schlesinger--Zudilin $q$MZVs:
$\zeta_q^{\mathrm{SZ}}(1, 0) = \zeta_q^{\mathrm{SZ}}(2)$. -/
theorem example_schlesingerZudilin_one_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    schlesingerZudilinQMZV q [1, 0] = schlesingerZudilinQMZV q [2] := by
  have hchain := example_connectedSum_one_zero hq0 hq1 (x := 0) (by norm_num)
  calc
    schlesingerZudilinQMZV q [1, 0] = connectedSum q [1, 0] [] 0 :=
      (connectedSum_nil_right_zero q [1, 0]).symm
    _ = connectedSum q [] [2] 0 := hchain.1.trans (hchain.2.1.trans hchain.2.2.1)
    _ = connectedSum q [2] [] 0 := connectedSum_comm q [] [2] 0
    _ = schlesingerZudilinQMZV q [2] := connectedSum_nil_right_zero q [2]

end Papers.arxiv_2111_00058
