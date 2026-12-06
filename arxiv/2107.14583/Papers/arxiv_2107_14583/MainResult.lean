module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir N. Potapov, "An Upper Bound on the
   Number of Bent Functions", arXiv:2107.14583 (v1), https://arxiv.org/abs/2107.14583, DOI:
   https://doi.org/10.1109/REDUNDANCY52534.2021.9606445. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14583.BentDegree
public import Papers.arxiv_2107_14583.CosetDistribution

/-!
# Main Upper Bound on the Number of Bent Functions

This module formalizes the main upper bound on the number of $n$-ary bent functions $N_n$ from
Section 3, the Abstract, and the Introduction of Vladimir N. Potapov, *"An Upper Bound on the
Number of Bent Functions"* (`arXiv:2107.14583v1`), under standard Lean axioms:

1. **Explicit non-degenerate linear and affine transformations and coset sign-sum averaging**:
   Construction of the basis vectors `ePerp0` and `ePerp1` of $\Gamma_{n-2}^\perp$, the explicit
   linear equivalence `shearSwapEquiv` mapping $\Gamma_{n-2}^\perp$ to $\mathrm{span}(e_0, v)$ for
   any $v \notin \{0, e_0\}$, the non-degenerate affine transformation `affineShearSwap`, the coset
   sign-sum identity `cosetSignSum_comp_affineShearSwap`, the pure-linear averaging bound
   `exists_linearEquiv_cosetSignSum_eq_two_le_half` on all $2^{n-2}$ cosets of $\Gamma_{n-2}^\perp$,
   the affine averaging bound `exists_isNondegenerateAffine_cosetSignSum_eq_two_bound` (and
   `exists_isNondegenerateAffine_cosetSignSum_eq_two_le_half` for $|S| \le 2^{n-2}$ and $n \ge 4$),
   and the combined extended-affine representative existence theorem
   `exists_isBentEquivalent_cosetSignSum_bounds`.
2. **Canonical representatives, dual-restriction fibers, and explicit finite-$n$ upper bound**:
   The embedded recovery Hamming ball `recoveryFaceBall` of size $Q_n = \mathrm{recoveryBallCard}\,n
   = \sum_{i=0}^{n/2} \binom{n-2}{i}$, the finset `canonicalBentReps` of canonical bent
   representatives, the covering bound `numBentFunctions_le_mul_card_canonicalBentReps`, the
   coset-restriction fiber bound `card_filter_canonicalBentReps_dualFaceRestriction_le` via
   `card_fourSignSum_eq_mul_ite`, the eighth-power integer monotonicity inequality
   `pow_eight_four_pow_mul_six_pow_le`, and the explicit finite-$n$ upper bound
   `numBentFunctions_le_explicit_real`:
   $$N_n \le 2^{n^2 + 2n + 1} T_n 4^{Q_n / 2} 6^{3 Q_n / 8}$$
   for all $n \ge 4$, where $T_n = \mathrm{dualRestrictionBound}\,n = 2^{Q_n}$.
3. **Asymptotic upper bounds on $N_n$ and $\log_2 N_n$**:
   The explicit $O(n^{-1/2})$ error sequence `bentBoundError` with `tendsto_bentBoundError`, the
   main asymptotic bound `numBentFunctions_le_main_asymp` and
   `exists_tendsto_zero_numBentFunctions_le`:
   $$N_n \le 6^{3 \cdot 2^{n-6}} 2^{2^{n-2}(1 + o(1))},$$
   and the base-2 asymptotic bounds `numBentFunctions_lt_abstract_asymp`,
   `exists_tendsto_zero_numBentFunctions_lt`, `logb_two_numBentFunctions_le_intro_asymp`, and
   `exists_tendsto_zero_logb_two_numBentFunctions_le`:
   $$N_n < 2^{3 \cdot 2^{n-3}(1 + o(1))}, \qquad \log_2 N_n \le 3 \cdot 2^{n-3}(1 + o(1)).$$

## Main declarations

* `Papers.arxiv_2107_14583.ePerp0`, `Papers.arxiv_2107_14583.ePerp1`: standard basis vectors of
  the $2$-dimensional dual subspace $\Gamma_{n-2}^\perp$.
* `Papers.arxiv_2107_14583.shearSwapEquiv`: explicit linear equivalence on $\mathbb{F}_2^n$ fixing
  `ePerp0 n` and sending `ePerp1 n` to any vector $v \notin \{0, \mathrm{ePerp0}\,n\}$.
* `Papers.arxiv_2107_14583.affineShearSwap`: non-degenerate affine transformation
  $x \mapsto \mathrm{shearSwapEquiv}(x) \oplus c$.
* `Papers.arxiv_2107_14583.exists_linearEquiv_cosetSignSum_eq_two_le_half`: existence of a linear
  equivalence $L$ of $\mathbb{F}_2^n$ ($n \ge 4$) such that at most $\frac{1}{2}$ of the $2^{n-2}$
  cosets of $\Gamma_{n-2}^\perp$ have $|\mathrm{cosetSignSum}_n(b \circ L, z)| = 2$.
* `Papers.arxiv_2107_14583.exists_isNondegenerateAffine_cosetSignSum_eq_two_bound`: existence of a
  non-degenerate affine transformation $A$ achieving the average $\pm 2$ coset sign-sum bound on any
  finset $S$.
* `Papers.arxiv_2107_14583.exists_isBentEquivalent_cosetSignSum_bounds`: existence of an
  extended-affine equivalent bent function $b'$ satisfying both the $\le \frac{1}{2}$ bound on
  $|\mathrm{cosetSignSum}| = 2$ and the $\le \frac{3}{4}$ bound on $\mathrm{cosetSignSum} = 0$.
* `Papers.arxiv_2107_14583.recoveryFaceBall`, `Papers.arxiv_2107_14583.canonicalBentReps`:
  embedded recovery Hamming ball in $\Gamma_{n-2}$ and finset of canonical bent representatives.
* `Papers.arxiv_2107_14583.numBentFunctions_le_explicit_real`: explicit finite-$n$ bound
  $N_n \le 2^{n^2 + 2n + 1} T_n 4^{Q_n / 2} 6^{3 Q_n / 8}$ for $n \ge 4$.
* `Papers.arxiv_2107_14583.bentBoundError`, `Papers.arxiv_2107_14583.tendsto_bentBoundError`:
  explicit non-negative $O(n^{-1/2})$ error sequence tending to $0$ as $n \to \infty$.
* `Papers.arxiv_2107_14583.numBentFunctions_le_main_asymp`,
  `Papers.arxiv_2107_14583.exists_tendsto_zero_numBentFunctions_le`: main asymptotic upper bound
  $N_n \le 6^{3 \cdot 2^{n-6}} 2^{2^{n-2}(1 + o(1))}$.
* `Papers.arxiv_2107_14583.numBentFunctions_lt_abstract_asymp`,
  `Papers.arxiv_2107_14583.exists_tendsto_zero_numBentFunctions_lt`,
  `Papers.arxiv_2107_14583.logb_two_numBentFunctions_le_intro_asymp`,
  `Papers.arxiv_2107_14583.exists_tendsto_zero_logb_two_numBentFunctions_le`: asymptotic upper
  bounds $N_n < 2^{3 \cdot 2^{n-3}(1 + o(1))}$ and $\log_2 N_n \le 3 \cdot 2^{n-3}(1 + o(1))$.

## Source correspondence

* Abstract, lines 66–70: `numBentFunctions_lt_abstract_asymp`,
  `exists_tendsto_zero_numBentFunctions_lt`.
* Section 1, lines 124–125: `logb_two_numBentFunctions_le_intro_asymp`,
  `exists_tendsto_zero_logb_two_numBentFunctions_le`.
* Section 3, lines 206–209 (Theorem 1): `bentBoundError`, `tendsto_bentBoundError`,
  `numBentFunctions_le_main_asymp`, `exists_tendsto_zero_numBentFunctions_le`.
* Section 3, lines 229–242: `ePerp0`, `ePerp1`, `shearSwapEquiv`, `affineShearSwap`,
  `cosetSignSum_comp_affineShearSwap`, `exists_linearEquiv_cosetSignSum_eq_two_le_half`,
  `exists_isNondegenerateAffine_cosetSignSum_eq_two_bound`,
  `exists_isNondegenerateAffine_cosetSignSum_eq_two_le_half`,
  `exists_isBentEquivalent_cosetSignSum_bounds`.
* Section 3, lines 243–256: `recoveryFaceBall`, `canonicalBentReps`,
  `numBentFunctions_le_mul_card_canonicalBentReps`,
  `card_filter_canonicalBentReps_dualFaceRestriction_le`, `pow_eight_four_pow_mul_six_pow_le`,
  `four_pow_mul_six_pow_le_rpow`, `numBentFunctions_le_explicit_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_14583

/-! ### Part 1: Explicit Linear and Affine Transformations and Coset Sign-Sum Averaging -/

private theorem zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem zmod2_add_self' (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private theorem zmod2_vec_add_self' {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self' (x i)

/-- The first standard generator `perpEmbed n ![1, 0]` of the $2$-dimensional dual subspace
$\Gamma_{n-2}^\perp \subseteq \mathbb{F}_2^n$, supported at coordinate $n - 2$. -/
def ePerp0 (n : ℕ) : Fin n → ZMod 2 := perpEmbed n ![1, 0]

/-- Definitional unfolding of `ePerp0`. -/
theorem ePerp0_def (n : ℕ) : ePerp0 n = perpEmbed n ![1, 0] := rfl

/-- Coordinate evaluation of `ePerp0`. -/
@[simp, grind =]
theorem ePerp0_apply (n : ℕ) (i : Fin n) :
    ePerp0 n i = if i.val = n - 2 then 1 else 0 := by
  simp only [ePerp0_def, perpEmbed_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; split_ifs <;> rfl

/-- The second standard generator `perpEmbed n ![0, 1]` of the $2$-dimensional dual subspace
$\Gamma_{n-2}^\perp \subseteq \mathbb{F}_2^n$, supported at coordinate $n - 1$. -/
def ePerp1 (n : ℕ) : Fin n → ZMod 2 := perpEmbed n ![0, 1]

/-- Definitional unfolding of `ePerp1`. -/
theorem ePerp1_def (n : ℕ) : ePerp1 n = perpEmbed n ![0, 1] := rfl

/-- Coordinate evaluation of `ePerp1` when $n \ge 2$. -/
theorem ePerp1_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ePerp1 n i = if i.val = n - 1 then 1 else 0 := by
  simp only [ePerp1_def, perpEmbed_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; split_ifs <;> first | omega | rfl

/-- For $n \ge 2$, `ePerp0 n` is nonzero. -/
theorem ePerp0_ne_zero {n : ℕ} (hn : 2 ≤ n) : ePerp0 n ≠ 0 := by
  intro h; have h0 : ePerp0 n ⟨n - 2, by omega⟩ = 0 := congr_fun h ⟨n - 2, by omega⟩; simp at h0

/-- For $n \ge 2$, `ePerp1 n` is nonzero. -/
theorem ePerp1_ne_zero {n : ℕ} (hn : 2 ≤ n) : ePerp1 n ≠ 0 := by
  intro h; have h1 : ePerp1 n ⟨n - 1, by omega⟩ = 0 := congr_fun h ⟨n - 1, by omega⟩
  rw [ePerp1_apply_of_two_le hn] at h1; simp at h1

/-- For $n \ge 2$, `ePerp1 n` is distinct from `ePerp0 n`. -/
theorem ePerp1_ne_ePerp0 {n : ℕ} (hn : 2 ≤ n) : ePerp1 n ≠ ePerp0 n := by
  intro h
  have h1 : ePerp1 n ⟨n - 2, by omega⟩ = ePerp0 n ⟨n - 2, by omega⟩ :=
    congr_fun h ⟨n - 2, by omega⟩
  rw [ePerp1_apply_of_two_le hn, ePerp0_apply] at h1
  have hne : n - 2 ≠ n - 1 := by omega
  simp [hne] at h1

/-- Decomposition of `perpEmbed n u` as a linear combination of `ePerp0 n` and `ePerp1 n`. -/
theorem perpEmbed_eq_smul_ePerp0_add_smul_ePerp1 (n : ℕ) (u : Fin 2 → ZMod 2) :
    perpEmbed n u = u 0 • ePerp0 n + u 1 • ePerp1 n := by
  ext i
  simp only [perpEmbed_apply, Pi.add_apply, Pi.smul_apply, ePerp0_def, ePerp1_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  split_ifs <;> ring

/-- Every vector $v \notin \{0, \mathrm{ePerp0}\,n\}$ ($n \ge 2$) has at least one coordinate
$k$ with $k \neq n - 2$ and $v_k = 1$. -/
theorem exists_coord_ne_sub_two_eq_one {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → ZMod 2} (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) :
    ∃ k : Fin n, k.val ≠ n - 2 ∧ v k = 1 := by
  by_contra hnot; push Not at hnot
  have hzero : ∀ k : Fin n, k.val ≠ n - 2 → v k = 0 := fun k hk ↦
    (zmod2_eq_zero_or_one' (v k)).resolve_right (hnot k hk)
  let i₀ : Fin n := ⟨n - 2, by omega⟩
  rcases zmod2_eq_zero_or_one' (v i₀) with h0 | h1
  · apply hv0; ext i
    by_cases hi : i.val = n - 2
    · have hii : i = i₀ := Fin.ext hi; rw [hii, h0, Pi.zero_apply]
    · rw [hzero i hi, Pi.zero_apply]
  · apply hve; ext i; rw [ePerp0_apply]
    by_cases hi : i.val = n - 2
    · have hii : i = i₀ := Fin.ext hi; rw [hii, h1]; simp [i₀]
    · simp [hi, hzero i hi]

/-- Linear shear map on $\mathbb{F}_2^n$ ($n \ge 2$) adding $x_{n-1} (w \oplus \mathrm{ePerp1}\,n)$
to $x$. -/
def shearLastLinearMap {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x := x + x ⟨n - 1, by omega⟩ • (w + ePerp1 n)
  map_add' x y := by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' c x := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- When $w_{n-1} = 1$, `shearLastLinearMap hn w` is an involution on $\mathbb{F}_2^n$. -/
theorem shearLastLinearMap_involutive {n : ℕ} (hn : 2 ≤ n)
    {w : Fin n → ZMod 2} (hw : w ⟨n - 1, by omega⟩ = 1) (x : Fin n → ZMod 2) :
    shearLastLinearMap hn w (shearLastLinearMap hn w x) = x := by
  have hd : (w + ePerp1 n) ⟨n - 1, by omega⟩ = 0 := by
    rw [Pi.add_apply, hw, ePerp1_apply_of_two_le hn]; simp [zmod2_add_self']
  have hlast : (shearLastLinearMap hn w x) ⟨n - 1, by omega⟩ = x ⟨n - 1, by omega⟩ := by
    change x ⟨n - 1, by omega⟩ + x ⟨n - 1, by omega⟩ * (w + ePerp1 n) ⟨n - 1, by omega⟩ = _
    rw [hd, mul_zero, add_zero]
  change shearLastLinearMap hn w x +
      (shearLastLinearMap hn w x) ⟨n - 1, by omega⟩ • (w + ePerp1 n) = x
  rw [hlast]
  change (x + x ⟨n - 1, by omega⟩ • (w + ePerp1 n)) + x ⟨n - 1, by omega⟩ • (w + ePerp1 n) = x
  rw [add_assoc, zmod2_vec_add_self', add_zero]

/-- Linear equivalence on $\mathbb{F}_2^n$ ($n \ge 2$) induced by the involutive shear
`shearLastLinearMap hn w` when $w_{n-1} = 1$. -/
def shearLastEquiv {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ZMod 2) (hw : w ⟨n - 1, by omega⟩ = 1) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearEquiv.ofInvolutive (shearLastLinearMap hn w) (shearLastLinearMap_involutive hn hw)

/-- Evaluation of `shearLastEquiv`. -/
@[simp, grind =]
theorem shearLastEquiv_apply {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ZMod 2)
    (hw : w ⟨n - 1, by omega⟩ = 1) (x : Fin n → ZMod 2) :
    shearLastEquiv hn w hw x = x + x ⟨n - 1, by omega⟩ • (w + ePerp1 n) := rfl

/-- Linear equivalence on $\mathbb{F}_2^n$ swapping coordinates $i$ and $j$. -/
def coordSwapEquiv {n : ℕ} (i j : Fin n) : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x := x ∘ Equiv.swap i j
  invFun x := x ∘ Equiv.swap i j
  left_inv x := by ext k; simp [Function.comp]
  right_inv x := by ext k; simp [Function.comp]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `coordSwapEquiv`. -/
@[simp, grind =]
theorem coordSwapEquiv_apply {n : ℕ} (i j : Fin n) (x : Fin n → ZMod 2) :
    coordSwapEquiv i j x = x ∘ Equiv.swap i j := rfl

/-- Explicit linear equivalence on $\mathbb{F}_2^n$ ($n \ge 2$) fixing `ePerp0 n` and mapping
`ePerp1 n` to a given vector $v \notin \{0, \mathrm{ePerp0}\,n\}$. -/
noncomputable def shearSwapEquiv {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  let k : Fin n := Classical.choose (exists_coord_ne_sub_two_eq_one hn hv0 hve)
  let hk := Classical.choose_spec (exists_coord_ne_sub_two_eq_one hn hv0 hve)
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  let w : Fin n → ZMod 2 := v ∘ Equiv.swap k i₁
  have hw : w i₁ = 1 := by dsimp [w, Function.comp]; rw [Equiv.swap_apply_right]; exact hk.2
  (shearLastEquiv hn w hw).trans (coordSwapEquiv k i₁)

/-- `shearSwapEquiv` fixes the first dual basis vector `ePerp0 n`. -/
@[simp]
theorem shearSwapEquiv_ePerp0 {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) :
    shearSwapEquiv hn v hv0 hve (ePerp0 n) = ePerp0 n := by
  simp only [shearSwapEquiv, LinearEquiv.trans_apply, shearLastEquiv_apply, coordSwapEquiv_apply]
  set k : Fin n := Classical.choose (exists_coord_ne_sub_two_eq_one hn hv0 hve)
  have hk := Classical.choose_spec (exists_coord_ne_sub_two_eq_one hn hv0 hve)
  let i₀ : Fin n := ⟨n - 2, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have he0 : ePerp0 n i₁ = 0 := by
    rw [ePerp0_apply]; split_ifs with h <;> [({ dsimp [i₁] at h; omega }); rfl]
  change (ePerp0 n + ePerp0 n i₁ • (v ∘ Equiv.swap k i₁ + ePerp1 n)) ∘ Equiv.swap k i₁ = ePerp0 n
  rw [he0, zero_smul, add_zero]; ext i; dsimp [Function.comp]
  have hk0 : i₀ ≠ k := fun h ↦ hk.1 (congr_arg Fin.val h).symm
  have h10 : i₀ ≠ i₁ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hfix : Equiv.swap k i₁ i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne hk0 h10
  have hiff : (Equiv.swap k i₁ i).val = n - 2 ↔ i.val = n - 2 := by
    refine ⟨fun hval ↦ ?_, fun hval ↦ ?_⟩
    · have heq : Equiv.swap k i₁ i = i₀ := Fin.ext hval
      have hi : i = i₀ := by simpa [hfix] using congr_arg (Equiv.swap k i₁) heq
      exact congr_arg Fin.val hi
    · have hi : i = i₀ := Fin.ext hval; rw [hi, hfix]
  simp [ePerp0_apply, hiff]

/-- `shearSwapEquiv` maps the second dual basis vector `ePerp1 n` to $v$. -/
@[simp]
theorem shearSwapEquiv_ePerp1 {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) :
    shearSwapEquiv hn v hv0 hve (ePerp1 n) = v := by
  simp only [shearSwapEquiv, LinearEquiv.trans_apply, shearLastEquiv_apply, coordSwapEquiv_apply]
  set k : Fin n := Classical.choose (exists_coord_ne_sub_two_eq_one hn hv0 hve)
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have he1 : ePerp1 n i₁ = 1 := by rw [ePerp1_apply_of_two_le hn]; simp [i₁]
  change (ePerp1 n + ePerp1 n i₁ • (v ∘ Equiv.swap k i₁ + ePerp1 n)) ∘ Equiv.swap k i₁ = v
  rw [he1, one_smul]
  have hcancel : ePerp1 n + (v ∘ Equiv.swap k i₁ + ePerp1 n) = v ∘ Equiv.swap k i₁ := by
    rw [add_comm (v ∘ Equiv.swap k i₁), ← add_assoc, zmod2_vec_add_self', zero_add]
  rw [hcancel]; ext i; simp [Function.comp]

/-- Action of `shearSwapEquiv` on any vector `perpEmbed n u` in $\Gamma_{n-2}^\perp$. -/
theorem shearSwapEquiv_perpEmbed {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) (u : Fin 2 → ZMod 2) :
    shearSwapEquiv hn v hv0 hve (perpEmbed n u) = u 0 • ePerp0 n + u 1 • v := by
  rw [perpEmbed_eq_smul_ePerp0_add_smul_ePerp1, map_add, map_smul, map_smul,
    shearSwapEquiv_ePerp0, shearSwapEquiv_ePerp1]

/-- The non-degenerate affine transformation
$A_{v, c}(x) = \mathrm{shearSwapEquiv}(x) \oplus c$ on $\mathbb{F}_2^n$. -/
noncomputable def affineShearSwap {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) (c x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  shearSwapEquiv hn v hv0 hve x + c

/-- Definitional unfolding of `affineShearSwap`. -/
theorem affineShearSwap_def {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) (c x : Fin n → ZMod 2) :
    affineShearSwap hn v hv0 hve c x = shearSwapEquiv hn v hv0 hve x + c := rfl

/-- Evaluation of `affineShearSwap`. -/
@[simp, grind =]
theorem affineShearSwap_apply {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) (c x : Fin n → ZMod 2) :
    affineShearSwap hn v hv0 hve c x = shearSwapEquiv hn v hv0 hve x + c := rfl

/-- `affineShearSwap` is a non-degenerate affine transformation on $\mathbb{F}_2^n$. -/
theorem isNondegenerateAffine_affineShearSwap {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) (c : Fin n → ZMod 2) :
    IsNondegenerateAffine (affineShearSwap hn v hv0 hve c) :=
  ⟨shearSwapEquiv hn v hv0 hve, c, fun _ ↦ rfl⟩

private def finTwoPairEquiv : ZMod 2 × ZMod 2 ≃ (Fin 2 → ZMod 2) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv p := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private theorem sum_zmod2_int (f : ZMod 2 → ℤ) : (∑ a : ZMod 2, f a) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private theorem fourSignSum_eq_add_four (h : (Fin 2 → ZMod 2) → ZMod 2) :
    fourSignSum h =
      zmod2SignInt (h ![0, 0]) + zmod2SignInt (h ![1, 0]) +
        zmod2SignInt (h ![0, 1]) + zmod2SignInt (h ![1, 1]) := by
  rw [fourSignSum_def, ← Equiv.sum_comp finTwoPairEquiv, Fintype.sum_prod_type,
    sum_zmod2_int, sum_zmod2_int, sum_zmod2_int]; dsimp [finTwoPairEquiv]; ring

/-- The coset sign sum of $b \circ \mathrm{affineShearSwap}$ at $z$ equals the $2$-plane sign sum
`planeSignSum b (shearSwapEquiv z + c) (ePerp0 n) v`. -/
theorem cosetSignSum_comp_affineShearSwap {n : ℕ} (hn : 2 ≤ n)
    (b : (Fin n → ZMod 2) → ZMod 2) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) (c z : Fin n → ZMod 2) :
    cosetSignSum n (b ∘ affineShearSwap hn v hv0 hve c) z =
      planeSignSum b (shearSwapEquiv hn v hv0 hve z + c) (ePerp0 n) v := by
  rw [cosetSignSum_def, fourSignSum_eq_add_four, planeSignSum_def]
  have hval : ∀ u : Fin 2 → ZMod 2,
      cosetRestrict n (b ∘ affineShearSwap hn v hv0 hve c) z u =
        b ((shearSwapEquiv hn v hv0 hve z + c) + (u 0 • ePerp0 n + u 1 • v)) := fun u ↦ by
    rw [cosetRestrict_apply, Function.comp_apply, affineShearSwap_apply, map_add,
      shearSwapEquiv_perpEmbed]; congr 1; abel
  simp_rw [hval]
  have h00 : (![0, 0] : Fin 2 → ZMod 2) 0 • ePerp0 n + (![0, 0] : Fin 2 → ZMod 2) 1 • v = 0 := by
    simp
  have h10 : (![1, 0] : Fin 2 → ZMod 2) 0 • ePerp0 n + (![1, 0] : Fin 2 → ZMod 2) 1 • v =
      ePerp0 n := by simp
  have h01 : (![0, 1] : Fin 2 → ZMod 2) 0 • ePerp0 n + (![0, 1] : Fin 2 → ZMod 2) 1 • v = v := by
    simp
  have h11 : (![1, 1] : Fin 2 → ZMod 2) 0 • ePerp0 n + (![1, 1] : Fin 2 → ZMod 2) 1 • v =
      ePerp0 n + v := by simp
  rw [h00, h10, h01, h11, add_zero, ← add_assoc]

/-- At $c = 0$, the coset sign sum of $b \circ \mathrm{shearSwapEquiv}$ at $z$ equals
`planeSignSum b (shearSwapEquiv z) (ePerp0 n) v`. -/
theorem cosetSignSum_comp_shearSwapEquiv {n : ℕ} (hn : 2 ≤ n)
    (b : (Fin n → ZMod 2) → ZMod 2) (v : Fin n → ZMod 2)
    (hv0 : v ≠ 0) (hve : v ≠ ePerp0 n) (z : Fin n → ZMod 2) :
    cosetSignSum n (b ∘ shearSwapEquiv hn v hv0 hve) z =
      planeSignSum b (shearSwapEquiv hn v hv0 hve z) (ePerp0 n) v := by
  have h := cosetSignSum_comp_affineShearSwap hn b v hv0 hve 0 z
  have hcomp : (b ∘ affineShearSwap hn v hv0 hve 0) = (b ∘ shearSwapEquiv hn v hv0 hve) := by
    ext x; simp
  rwa [hcomp, add_zero] at h

private theorem card_nondegenerate_v_finset {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ v ≠ 0 ∧ v ≠ ePerp0 n).card =
      2 * (2 ^ (n - 1) - 1) := by
  have hcard : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have heq : (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ v ≠ 0 ∧ v ≠ ePerp0 n) =
      (Finset.univ.erase 0).erase (ePerp0 n) := by ext v; simp [and_comm]
  rw [heq,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ePerp0_ne_zero hn, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ 0), hcard]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

/-- Averaging over non-degenerate affine transformations `affineShearSwap`: for $n \ge 2$, any bent
function $b : \mathbb{F}_2^n \to \mathbb{F}_2$, and any finite set $S \subseteq \mathbb{F}_2^n$ of
coset representatives, there exists a non-degenerate affine transformation $A : \mathbb{F}_2^n \to
\mathbb{F}_2^n$ such that
$(2^{n-1} - 1) |\{z \in S \mid |\mathrm{cosetSignSum}_n(b \circ A, z)| = 2\}| \le 2^{n-2} |S|$. -/
theorem exists_isNondegenerateAffine_cosetSignSum_eq_two_bound {n : ℕ} (hn : 2 ≤ n)
    {b : (Fin n → ZMod 2) → ZMod 2} (hb : IsBent b) (S : Finset (Fin n → ZMod 2)) :
    ∃ A : (Fin n → ZMod 2) → (Fin n → ZMod 2),
      IsNondegenerateAffine A ∧
      (2 ^ (n - 1) - 1) * (S.filter fun z ↦ |cosetSignSum n (b ∘ A) z| = 2).card ≤
        2 ^ (n - 2) * S.card := by
  let V := Finset.univ.filter fun v : Fin n → ZMod 2 ↦ v ≠ 0 ∧ v ≠ ePerp0 n
  have hV_card : V.card = 2 * (2 ^ (n - 1) - 1) := card_nondegenerate_v_finset hn
  have hcard_V : (Finset.univ : Finset {v // v ∈ V}).card = 2 * (2 ^ (n - 1) - 1) := by
    rw [Finset.univ_eq_attach, Finset.card_attach, hV_card]
  have hcard_univ : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  let F : {v // v ∈ V} → (Fin n → ZMod 2) → ℕ := fun v c ↦
    (S.filter fun z ↦ |cosetSignSum n (b ∘ affineShearSwap hn v.1
      (Finset.mem_filter.mp v.2).2.1 (Finset.mem_filter.mp v.2).2.2 c) z| = 2).card
  have hsum_c : ∀ (v : {v // v ∈ V}) (z : Fin n → ZMod 2),
      (∑ c : Fin n → ZMod 2, if |cosetSignSum n (b ∘ affineShearSwap hn v.1
        (Finset.mem_filter.mp v.2).2.1 (Finset.mem_filter.mp v.2).2.2 c) z| = 2 then 1 else 0) =
      ∑ w : Fin n → ZMod 2, if |planeSignSum b w (ePerp0 n) v.1| = 2 then 1 else 0 := by
    intro v z; simp_rw [cosetSignSum_comp_affineShearSwap]
    exact Equiv.sum_comp (Equiv.addLeft (shearSwapEquiv hn v.1 (Finset.mem_filter.mp v.2).2.1
      (Finset.mem_filter.mp v.2).2.2 z))
      (fun w ↦ if |planeSignSum b w (ePerp0 n) v.1| = 2 then 1 else 0)
  have hsum_v : ∀ w : Fin n → ZMod 2,
      (∑ v : {v // v ∈ V}, if |planeSignSum b w (ePerp0 n) v.1| = 2 then 1 else 0) =
        2 ^ (n - 1) := by
    intro w
    rw [Finset.univ_eq_attach, Finset.sum_attach V
      (fun v ↦ if |planeSignSum b w (ePerp0 n) v| = 2 then 1 else 0), ← Finset.card_filter]
    have hfilter : (V.filter fun v ↦ |planeSignSum b w (ePerp0 n) v| = 2) =
        Finset.univ.filter fun v : Fin n → ZMod 2 ↦
          v ≠ 0 ∧ v ≠ ePerp0 n ∧ |planeSignSum b w (ePerp0 n) v| = 2 := by
      ext v; simp [V, and_assoc]
    rw [hfilter]; exact card_filter_abs_planeSignSum_eq_two hb w (ePerp0_ne_zero hn)
  have htot :
      (∑ v : {v // v ∈ V}, ∑ c : Fin n → ZMod 2, F v c) = S.card * 2 ^ n * 2 ^ (n - 1) := by
    dsimp [F]; simp_rw [Finset.card_filter]
    calc
      (∑ v : {v // v ∈ V}, ∑ c : Fin n → ZMod 2, ∑ z ∈ S,
          if |cosetSignSum n (b ∘ affineShearSwap hn v.1 (Finset.mem_filter.mp v.2).2.1
            (Finset.mem_filter.mp v.2).2.2 c) z| = 2 then 1 else 0)
        = ∑ v : {v // v ∈ V}, ∑ z ∈ S, ∑ c : Fin n → ZMod 2,
            if |cosetSignSum n (b ∘ affineShearSwap hn v.1 (Finset.mem_filter.mp v.2).2.1
              (Finset.mem_filter.mp v.2).2.2 c) z| = 2 then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ z ∈ S, ∑ w : Fin n → ZMod 2, ∑ v : {v // v ∈ V},
            if |planeSignSum b w (ePerp0 n) v.1| = 2 then 1 else 0 := by
          simp_rw [hsum_c]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = S.card * 2 ^ n * 2 ^ (n - 1) := by
          simp_rw [hsum_v, Finset.sum_const, hcard_univ, smul_eq_mul, mul_assoc]
  have h2pow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hA_pos : 0 < 2 ^ (n - 1) - 1 := by have := Nat.one_le_two_pow (n := n - 2); omega
  have hex : ∃ (v : {v // v ∈ V}) (c : Fin n → ZMod 2),
      (2 ^ (n - 1) - 1) * F v c ≤ 2 ^ (n - 2) * S.card := by
    by_contra hnot; push Not at hnot
    have hlt : (∑ _v : {v // v ∈ V}, ∑ _c : Fin n → ZMod 2, (2 ^ (n - 2) * S.card + 1)) ≤
        ∑ v : {v // v ∈ V}, ∑ c : Fin n → ZMod 2, (2 ^ (n - 1) - 1) * F v c :=
      Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun c _ ↦ hnot v c
    simp_rw [Finset.sum_const, hcard_univ, hcard_V, smul_eq_mul, ← Finset.mul_sum] at hlt
    rw [htot, h2pow] at hlt
    have hprod_pos : 0 < (2 * 2 ^ (n - 2) - 1) * 2 ^ n := Nat.mul_pos (by omega) (by positivity)
    have hring1 : 2 * (2 * 2 ^ (n - 2) - 1) * (2 ^ n * (2 ^ (n - 2) * S.card + 1)) =
        ((2 * 2 ^ (n - 2) - 1) * 2 ^ n) * (2 * 2 ^ (n - 2) * S.card + 2) := by ring
    have hring2 : (2 * 2 ^ (n - 2) - 1) * (S.card * 2 ^ n * (2 * 2 ^ (n - 2))) =
        ((2 * 2 ^ (n - 2) - 1) * 2 ^ n) * (2 * 2 ^ (n - 2) * S.card) := by ring
    rw [hring1, hring2] at hlt
    have hcancel := Nat.le_of_mul_le_mul_left hlt hprod_pos; omega
  rcases hex with ⟨v, c, hvc⟩
  exact ⟨affineShearSwap hn v.1 (Finset.mem_filter.mp v.2).2.1
      (Finset.mem_filter.mp v.2).2.2 c,
    isNondegenerateAffine_affineShearSwap hn v.1 (Finset.mem_filter.mp v.2).2.1
      (Finset.mem_filter.mp v.2).2.2 c, hvc⟩

/-- Arithmetic step from $(2^{n-1} - 1) k \le 2^{n-2} m$ to $2 k \le m$ when $n \ge 4$ and
$m \le 2^{n-2}$: since $m \le 2^{n-2} < 2^{n-1} - 1$, multiplying by $2$ yields
$(2^{n-1} - 1)(2k) \le (2^{n-1} - 1)m + m < (2^{n-1} - 1)(m + 1)$, so $2k \le m$. -/
theorem two_mul_le_of_mul_le_two_pow {n k m : ℕ} (hn : 4 ≤ n) (hm : m ≤ 2 ^ (n - 2))
    (h : (2 ^ (n - 1) - 1) * k ≤ 2 ^ (n - 2) * m) : 2 * k ≤ m := by
  have hpow4 : 4 ≤ 2 ^ (n - 2) :=
    (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have h2pow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hm_lt : m < 2 ^ (n - 1) - 1 := by omega
  have hmul : (2 ^ (n - 1) - 1) * (2 * k) < (2 ^ (n - 1) - 1) * (m + 1) := by
    calc (2 ^ (n - 1) - 1) * (2 * k) = 2 * ((2 ^ (n - 1) - 1) * k) := by ring
      _ ≤ 2 * (2 ^ (n - 2) * m) := Nat.mul_le_mul_left 2 h
      _ = (2 ^ (n - 1) - 1) * m + m := by
          have hsub : 2 * 2 ^ (n - 2) = (2 ^ (n - 1) - 1) + 1 := by omega
          calc 2 * (2 ^ (n - 2) * m) = (2 * 2 ^ (n - 2)) * m := by ring
            _ = ((2 ^ (n - 1) - 1) + 1) * m := by rw [hsub]
            _ = (2 ^ (n - 1) - 1) * m + m := by ring
      _ < (2 ^ (n - 1) - 1) * m + (2 ^ (n - 1) - 1) := Nat.add_lt_add_left hm_lt _
      _ = (2 ^ (n - 1) - 1) * (m + 1) := by ring
  have hlt : 2 * k < m + 1 := Nat.lt_of_mul_lt_mul_left hmul; omega

/-- For $n \ge 4$, any bent function $b : \mathbb{F}_2^n \to \mathbb{F}_2$, and any finset
$S \subseteq \mathbb{F}_2^n$ of size $|S| \le 2^{n-2}$, there exists a non-degenerate affine
transformation $A$ such that at most $\frac{1}{2}$ of the elements $z \in S$ satisfy
$|\mathrm{cosetSignSum}_n(b \circ A, z)| = 2$. -/
theorem exists_isNondegenerateAffine_cosetSignSum_eq_two_le_half {n : ℕ} (hn : 4 ≤ n)
    {b : (Fin n → ZMod 2) → ZMod 2} (hb : IsBent b)
    (S : Finset (Fin n → ZMod 2)) (hS : S.card ≤ 2 ^ (n - 2)) :
    ∃ A : (Fin n → ZMod 2) → (Fin n → ZMod 2),
      IsNondegenerateAffine A ∧
      2 * (S.filter fun z ↦ |cosetSignSum n (b ∘ A) z| = 2).card ≤ S.card := by
  rcases exists_isNondegenerateAffine_cosetSignSum_eq_two_bound (by omega) hb S with ⟨A, hA, hle⟩
  exact ⟨A, hA, two_mul_le_of_mul_le_two_pow hn hS hle⟩

private def facePerpEquiv' {n : ℕ} (hn : 2 ≤ n) :
    (Fin (n - 2) → ZMod 2) × (Fin 2 → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun p := embedFace n p.1 + perpEmbed n p.2
  invFun x := (projFace n x, projPerp n x)
  left_inv p := by
    ext i
    · change (projFace n (embedFace n p.1 + perpEmbed n p.2)) i = p.1 i
      rw [projFace_add, projFace_embedFace, projFace_perpEmbed, add_zero]
    · change (projPerp n (embedFace n p.1 + perpEmbed n p.2)) i = p.2 i
      rw [projPerp_add, projPerp_embedFace, projPerp_perpEmbed hn, zero_add]
  right_inv x := embedFace_projFace_add_perpEmbed_projPerp hn x

/-- Pure-linear transformation bound across all $2^{n-2}$ cosets of $\Gamma_{n-2}^\perp$: for
$n \ge 4$ and any bent function $b : \mathbb{F}_2^n \to \mathbb{F}_2$, there exists a linear
equivalence $L : \mathbb{F}_2^n \simeq_{\mathbb{F}_2} \mathbb{F}_2^n$ such that the proportion of
$2$-dimensional cosets $\mathrm{embedFace}_n(y) \oplus \Gamma_{n-2}^\perp$ ($y \in
\mathbb{F}_2^{n-2}$) with $|\mathrm{cosetSignSum}_n(b \circ L, \mathrm{embedFace}_n(y))| = 2$ is at
most $\frac{1}{2}$. -/
theorem exists_linearEquiv_cosetSignSum_eq_two_le_half {n : ℕ} (hn : 4 ≤ n)
    {b : (Fin n → ZMod 2) → ZMod 2} (hb : IsBent b) :
    ∃ L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
      2 * (Finset.univ.filter fun y : Fin (n - 2) → ZMod 2 ↦
        |cosetSignSum n (b ∘ L) (embedFace n y)| = 2).card ≤ 2 ^ (n - 2) := by
  have hn2 : 2 ≤ n := by omega
  let V := Finset.univ.filter fun v : Fin n → ZMod 2 ↦ v ≠ 0 ∧ v ≠ ePerp0 n
  have hV_card : V.card = 2 * (2 ^ (n - 1) - 1) := card_nondegenerate_v_finset hn2
  have hcard_V : (Finset.univ : Finset {v // v ∈ V}).card = 2 * (2 ^ (n - 1) - 1) := by
    rw [Finset.univ_eq_attach, Finset.card_attach, hV_card]
  let K : {v // v ∈ V} → ℕ := fun v ↦
    (Finset.univ.filter fun y : Fin (n - 2) → ZMod 2 ↦ |cosetSignSum n
      (b ∘ shearSwapEquiv hn2 v.1 (Finset.mem_filter.mp v.2).2.1
        (Finset.mem_filter.mp v.2).2.2) (embedFace n y)| = 2).card
  have hfour_K : ∀ v : {v // v ∈ V},
      4 * K v = ∑ w : Fin n → ZMod 2, if |planeSignSum b w (ePerp0 n) v.1| = 2 then 1 else 0 := by
    intro v
    let L := shearSwapEquiv hn2 v.1 (Finset.mem_filter.mp v.2).2.1 (Finset.mem_filter.mp v.2).2.2
    have h1 : 4 * K v = ∑ p : (Fin (n - 2) → ZMod 2) × (Fin 2 → ZMod 2),
        if |cosetSignSum n (b ∘ L) (facePerpEquiv' hn2 p)| = 2 then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      change 4 * K v = ∑ y : Fin (n - 2) → ZMod 2, ∑ u : Fin 2 → ZMod 2,
        if |cosetSignSum n (b ∘ L) (embedFace n y + perpEmbed n u)| = 2 then 1 else 0
      simp_rw [cosetSignSum_add_perpEmbed, Finset.sum_const,
        show (Finset.univ : Finset (Fin 2 → ZMod 2)).card = 4 by decide, smul_eq_mul,
        ← Finset.mul_sum, ← Finset.card_filter]; rfl
    have h2 : (∑ p : (Fin (n - 2) → ZMod 2) × (Fin 2 → ZMod 2),
        if |cosetSignSum n (b ∘ L) (facePerpEquiv' hn2 p)| = 2 then 1 else 0) =
        ∑ x : Fin n → ZMod 2, if |cosetSignSum n (b ∘ L) x| = 2 then 1 else 0 :=
      Equiv.sum_comp (facePerpEquiv' hn2) (fun x ↦ if |cosetSignSum n (b ∘ L) x| = 2 then 1 else 0)
    rw [h1, h2]; dsimp [L]; simp_rw [cosetSignSum_comp_shearSwapEquiv]
    exact Equiv.sum_comp L.toEquiv (fun w ↦ if |planeSignSum b w (ePerp0 n) v.1| = 2 then 1 else 0)
  have hsum_v : ∀ w : Fin n → ZMod 2,
      (∑ v : {v // v ∈ V}, if |planeSignSum b w (ePerp0 n) v.1| = 2 then 1 else 0) =
        2 ^ (n - 1) := by
    intro w
    rw [Finset.univ_eq_attach, Finset.sum_attach V
      (fun v ↦ if |planeSignSum b w (ePerp0 n) v| = 2 then 1 else 0), ← Finset.card_filter]
    have hfilter : (V.filter fun v ↦ |planeSignSum b w (ePerp0 n) v| = 2) =
        Finset.univ.filter fun v : Fin n → ZMod 2 ↦
          v ≠ 0 ∧ v ≠ ePerp0 n ∧ |planeSignSum b w (ePerp0 n) v| = 2 := by
      ext v; simp [V, and_assoc]
    rw [hfilter]; exact card_filter_abs_planeSignSum_eq_two hb w (ePerp0_ne_zero hn2)
  have hcard_univ : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have htot : 4 * (∑ v : {v // v ∈ V}, K v) = 2 ^ n * 2 ^ (n - 1) := by
    rw [Finset.mul_sum]; simp_rw [hfour_K]; rw [Finset.sum_comm]
    simp_rw [hsum_v, Finset.sum_const, hcard_univ, smul_eq_mul]
  have h2n : 2 ^ n = 4 * 2 ^ (n - 2) := by
    (conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]); ring
  have h2pow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hsumK : (∑ v : {v // v ∈ V}, K v) = 2 * (2 ^ (n - 2) * 2 ^ (n - 2)) := by
    have : 4 * (∑ v : {v // v ∈ V}, K v) = 4 * (2 * (2 ^ (n - 2) * 2 ^ (n - 2))) := by
      rw [htot, h2n, h2pow]; ring
    omega
  have hA_pos : 0 < 2 ^ (n - 1) - 1 := by have := Nat.one_le_two_pow (n := n - 2); omega
  have hex : ∃ v : {v // v ∈ V}, (2 ^ (n - 1) - 1) * K v ≤ 2 ^ (n - 2) * 2 ^ (n - 2) := by
    by_contra hnot; push Not at hnot
    have hlt : (∑ _v : {v // v ∈ V}, (2 ^ (n - 2) * 2 ^ (n - 2) + 1)) ≤
        ∑ v : {v // v ∈ V}, (2 ^ (n - 1) - 1) * K v := Finset.sum_le_sum fun v _ ↦ hnot v
    rw [Finset.sum_const, hcard_V, smul_eq_mul, ← Finset.mul_sum, hsumK] at hlt
    have hring : 2 * (2 ^ (n - 1) - 1) * (2 ^ (n - 2) * 2 ^ (n - 2) + 1) =
        (2 ^ (n - 1) - 1) * (2 * (2 ^ (n - 2) * 2 ^ (n - 2))) + 2 * (2 ^ (n - 1) - 1) := by ring
    omega
  rcases hex with ⟨v, hv⟩
  exact ⟨shearSwapEquiv hn2 v.1 (Finset.mem_filter.mp v.2).2.1 (Finset.mem_filter.mp v.2).2.2,
    two_mul_le_of_mul_le_two_pow hn le_rfl hv⟩

/-- Combined extended-affine representative existence theorem: for $n \ge 4$, any bent function
$b : \mathbb{F}_2^n \to \mathbb{F}_2$, and any finset $S \subseteq \mathbb{F}_2^n$ with
$|S| \le 2^{n-2}$, there exists a bent function $b'$ extended-affine equivalent to $b$ such that
on $S$, at most $\frac{1}{2}$ of the cosets have $|\mathrm{cosetSignSum}_n(b', z)| = 2$ and at most
$\frac{3}{4}$ of the remaining cosets have $\mathrm{cosetSignSum}_n(b', z) = 0$. -/
theorem exists_isBentEquivalent_cosetSignSum_bounds {n : ℕ} (hn : 4 ≤ n)
    {b : (Fin n → ZMod 2) → ZMod 2} (hb : IsBent b)
    (S : Finset (Fin n → ZMod 2)) (hS : S.card ≤ 2 ^ (n - 2)) :
    ∃ b' : (Fin n → ZMod 2) → ZMod 2,
      IsBent b' ∧ IsBentEquivalent b' b ∧
      2 * (S.filter fun z ↦ |cosetSignSum n b' z| = 2).card ≤ S.card ∧
      4 * (S.filter fun z ↦ cosetSignSum n b' z = 0).card ≤
        3 * (S.card - (S.filter fun z ↦ |cosetSignSum n b' z| = 2).card) := by
  rcases exists_isNondegenerateAffine_cosetSignSum_eq_two_le_half hn hb S hS with ⟨A, hA, hA_bound⟩
  rcases exists_isAffineBoolFun_cosetSignSum_bound (by omega) (b ∘ A) S with
    ⟨ℓ, hℓ, hℓ_eq2, hℓ_bound0⟩
  let b' : (Fin n → ZMod 2) → ZMod 2 := fun x ↦ b (A x) + ℓ x
  have hb' : IsBent b' := isBent_comp_affine_add hb hA hℓ
  have hequiv : IsBentEquivalent b' b := isBentEquivalent_symm ⟨A, ℓ, hA, hℓ, rfl⟩
  have hfilter2 : (S.filter fun z ↦ |cosetSignSum n b' z| = 2) =
      (S.filter fun z ↦ |cosetSignSum n (b ∘ A) z| = 2) := by
    ext z; simp only [Finset.mem_filter]; exact and_congr_right fun hz ↦ hℓ_eq2 z hz
  have hfilter0 : (S.filter fun z ↦ cosetSignSum n b' z = 0) =
      (S.filter fun z ↦ |cosetSignSum n b' z| = 0) := by ext z; simp [abs_eq_zero]
  have hcompl : (S.filter fun z ↦ |cosetSignSum n (b ∘ A) z| ≠ 2).card =
      S.card - (S.filter fun z ↦ |cosetSignSum n (b ∘ A) z| = 2).card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := S)
      (fun z ↦ |cosetSignSum n (b ∘ A) z| = 2)
    have hne : (S.filter fun z ↦ |cosetSignSum n (b ∘ A) z| ≠ 2) =
        (S.filter fun z ↦ ¬|cosetSignSum n (b ∘ A) z| = 2) := by ext z; simp
    rw [hne]; omega
  refine ⟨b', hb', hequiv, by rwa [hfilter2], ?_⟩
  rw [hfilter0, hfilter2, ← hcompl]; exact hℓ_bound0

/-! ### Part 2: Canonical Representatives and Explicit Finite-$n$ Upper Bound -/

/-- The embedded Hamming ball $B_{n/2}(\Gamma_{n-2}) \subseteq \mathbb{F}_2^n$ of coset
representatives in the $(n-2)$-dimensional coordinate face $\Gamma_{n-2}$. -/
def recoveryFaceBall (n : ℕ) : Finset (Fin n → ZMod 2) :=
  (hammingBall (n - 2) (n / 2)).image (embedFace n)

/-- Definitional unfolding of `recoveryFaceBall`. -/
theorem recoveryFaceBall_def (n : ℕ) :
    recoveryFaceBall n = (hammingBall (n - 2) (n / 2)).image (embedFace n) := rfl

/-- The cardinality of `recoveryFaceBall n` is $Q_n = \mathrm{recoveryBallCard}\,n$. -/
@[simp, grind =]
theorem card_recoveryFaceBall (n : ℕ) : (recoveryFaceBall n).card = recoveryBallCard n := by
  rw [recoveryFaceBall_def, Finset.card_image_of_injective _ (embedFace_injective n),
    recoveryBallCard_eq_card_hammingBall]

/-- The recovery ball size $Q_n = \mathrm{recoveryBallCard}\,n$ is at most $2^{n-2}$. -/
theorem recoveryBallCard_le_two_pow (n : ℕ) : recoveryBallCard n ≤ 2 ^ (n - 2) := by
  rw [recoveryBallCard_eq_card_hammingBall]
  calc (hammingBall (n - 2) (n / 2)).card
      ≤ (Finset.univ : Finset (Fin (n - 2) → ZMod 2)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ (n - 2) := by simp [Fintype.card_pi, ZMod.card]

/-- The cardinality of `recoveryFaceBall n` is at most $2^{n-2}$. -/
theorem card_recoveryFaceBall_le_two_pow (n : ℕ) : (recoveryFaceBall n).card ≤ 2 ^ (n - 2) := by
  rw [card_recoveryFaceBall]; exact recoveryBallCard_le_two_pow n

/-- For every $z \in B_{n/2}(\mathbb{F}_2^{n-2})$, `embedFace n z` belongs to
`recoveryFaceBall n`. -/
theorem embedFace_mem_recoveryFaceBall {n : ℕ} {z : Fin (n - 2) → ZMod 2}
    (hz : z ∈ hammingBall (n - 2) (n / 2)) : embedFace n z ∈ recoveryFaceBall n :=
  Finset.mem_image_of_mem (embedFace n) hz

/-- The finset of canonical bent function representatives $b' \in \mathrm{bentFunctions}\,n$
satisfying the optimal coset sign-sum proportion bounds on `recoveryFaceBall n`. -/
noncomputable def canonicalBentReps (n : ℕ) : Finset ((Fin n → ZMod 2) → ZMod 2) := by
  classical exact (bentFunctions n).filter fun b ↦
    2 * ((recoveryFaceBall n).filter fun z ↦ |cosetSignSum n b z| = 2).card ≤
      recoveryBallCard n ∧
    4 * ((recoveryFaceBall n).filter fun z ↦ cosetSignSum n b z = 0).card ≤
      3 * (recoveryBallCard n -
        ((recoveryFaceBall n).filter fun z ↦ |cosetSignSum n b z| = 2).card)

/-- Membership characterization for `canonicalBentReps n`. -/
@[simp, grind =]
theorem mem_canonicalBentReps_iff {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2} :
    b ∈ canonicalBentReps n ↔
      IsBent b ∧
      2 * ((recoveryFaceBall n).filter fun z ↦ |cosetSignSum n b z| = 2).card ≤
        recoveryBallCard n ∧
      4 * ((recoveryFaceBall n).filter fun z ↦ cosetSignSum n b z = 0).card ≤
        3 * (recoveryBallCard n -
          ((recoveryFaceBall n).filter fun z ↦ |cosetSignSum n b z| = 2).card) := by
  classical simp [canonicalBentReps]

/-- Every canonical bent representative is a bent function. -/
theorem canonicalBentReps_subset_bentFunctions (n : ℕ) :
    canonicalBentReps n ⊆ bentFunctions n :=
  fun _ hb ↦ mem_bentFunctions_iff.mpr (mem_canonicalBentReps_iff.mp hb).1

/-- For $n \ge 4$, every bent function belongs to the extended-affine equivalence class of some
canonical bent representative in `canonicalBentReps n`. -/
theorem bentFunctions_subset_biUnion_canonicalBentReps {n : ℕ} (hn : 4 ≤ n) :
    bentFunctions n ⊆ (canonicalBentReps n).biUnion bentEquivClass := by
  intro b hb; rw [mem_bentFunctions_iff] at hb
  rcases exists_isBentEquivalent_cosetSignSum_bounds hn hb
      (recoveryFaceBall n) (card_recoveryFaceBall_le_two_pow n) with ⟨b', hb', hequiv, h2, h0⟩
  rw [card_recoveryFaceBall] at h2 h0; rw [Finset.mem_biUnion]
  exact ⟨b', mem_canonicalBentReps_iff.mpr ⟨hb', h2, h0⟩, mem_bentEquivClass.mpr hequiv⟩

/-- For $n \ge 4$, the total number of bent functions $N_n$ is at most
$2^{n^2 + 2n + 1} |\mathrm{canonicalBentReps}\,n|$. -/
theorem numBentFunctions_le_mul_card_canonicalBentReps {n : ℕ} (hn : 4 ≤ n) :
    numBentFunctions n ≤ 2 ^ (n ^ 2 + 2 * n + 1) * (canonicalBentReps n).card := by
  calc numBentFunctions n
      ≤ ((canonicalBentReps n).biUnion bentEquivClass).card :=
        Finset.card_le_card (bentFunctions_subset_biUnion_canonicalBentReps hn)
    _ ≤ ∑ b' ∈ canonicalBentReps n, (bentEquivClass b').card := Finset.card_biUnion_le
    _ ≤ ∑ _b' ∈ canonicalBentReps n, 2 ^ (n ^ 2 + 2 * n + 1) :=
        Finset.sum_le_sum fun b' _ ↦ card_bentEquivClass_le b'
    _ = 2 ^ (n ^ 2 + 2 * n + 1) * (canonicalBentReps n).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For $n \ge 2$ and any two bent functions $b_1, b_2$ with the same dual face restriction
`dualFaceRestriction b₁ = dualFaceRestriction b₂`, all coset sign sums agree:
`cosetSignSum n b₁ z = cosetSignSum n b₂ z` for all $z \in \mathbb{F}_2^n$. -/
theorem cosetSignSum_eq_of_dualFaceRestriction_eq {n : ℕ} (hn : 2 ≤ n)
    {b₁ b₂ : (Fin n → ZMod 2) → ZMod 2} (hb₁ : IsBent b₁) (hb₂ : IsBent b₂)
    (hdual : dualFaceRestriction b₁ = dualFaceRestriction b₂) (z : Fin n → ZMod 2) :
    cosetSignSum n b₁ z = cosetSignSum n b₂ z := by
  refine cosetSignSum_eq_of_walshHadamard_eqOn_codimTwoFace hn ?_ z
  intro y hy
  rcases (mem_codimTwoFace_iff_exists_embedFace n y).mp hy with ⟨x, rfl⟩
  have hdx : dualBent b₁ (embedFace n x) = dualBent b₂ (embedFace n x) := congr_fun hdual x
  rw [walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent hb₁,
    walshHadamard_eq_two_pow_mul_zmod2Sign_dualBent hb₂, hdx]

/-- Product-of-indicators formula for the fiber size of `fourSignSum` at any $s \in \{-4, -2, 0, 2,
4\}$: $1$ if $|s| = 4$, $4$ if $|s| = 2$, and $6$ if $s = 0$. -/
theorem card_fourSignSum_eq_mul_ite_of_mem {s : ℤ} (hs : s ∈ ({-4, -2, 0, 2, 4} : Finset ℤ)) :
    (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦ fourSignSum h = s).card =
      (if |s| = 2 then 4 else 1) * (if s = 0 then 6 else 1) := by
  rw [card_fourSignSum_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Product-of-indicators formula for the fiber size of `fourSignSum` at `fourSignSum h₀`. -/
theorem card_fourSignSum_eq_mul_ite (h₀ : (Fin 2 → ZMod 2) → ZMod 2) :
    (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦
      fourSignSum h = fourSignSum h₀).card =
      (if |fourSignSum h₀| = 2 then 4 else 1) * (if fourSignSum h₀ = 0 then 6 else 1) :=
  card_fourSignSum_eq_mul_ite_of_mem (fourSignSum_mem h₀)

private theorem prod_ite_const_one {α : Type*} (S : Finset α)
    (P : α → Prop) [DecidablePred P] (c : ℕ) :
    (∏ z ∈ S, if P z then c else 1) = c ^ (S.filter P).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- For $n \ge 4$ and any $b_0 \in \mathrm{bentFunctions}\,n$, the number of bent functions
$b \in \mathrm{bentFunctions}\,n$ sharing the same dual face restriction as $b_0$ is at most
$4^{k_2} 6^{k_0}$, where $k_2$ and $k_0$ are the numbers of cosets in `recoveryFaceBall n` where
`cosetSignSum n b₀ z` has absolute value $2$ or value $0$, respectively. -/
theorem card_filter_bentFunctions_dualFaceRestriction_le {n : ℕ} (hn : 4 ≤ n)
    {b₀ : (Fin n → ZMod 2) → ZMod 2} (hb₀ : IsBent b₀) :
    ((bentFunctions n).filter fun b ↦
      dualFaceRestriction b = dualFaceRestriction b₀).card ≤
      4 ^ ((recoveryFaceBall n).filter fun z ↦ |cosetSignSum n b₀ z| = 2).card *
        6 ^ ((recoveryFaceBall n).filter fun z ↦ cosetSignSum n b₀ z = 0).card := by
  classical
  let F := (bentFunctions n).filter fun b ↦ dualFaceRestriction b = dualFaceRestriction b₀
  let PS : Finset (recoveryFaceBall n → ((Fin 2 → ZMod 2) → ZMod 2)) :=
    Fintype.piFinset fun z : recoveryFaceBall n ↦
      Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦
        fourSignSum h = cosetSignSum n b₀ z.1
  let Φ : ((Fin n → ZMod 2) → ZMod 2) → (recoveryFaceBall n → ((Fin 2 → ZMod 2) → ZMod 2)) :=
    fun b z ↦ cosetRestrict n b z.1
  have hmaps : ∀ b ∈ F, Φ b ∈ PS := by
    intro b hb; rw [Finset.mem_filter, mem_bentFunctions_iff] at hb
    rw [Fintype.mem_piFinset]; intro z; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩; dsimp [Φ]; rw [← cosetSignSum_def]
    exact cosetSignSum_eq_of_dualFaceRestriction_eq (by omega) hb.1 hb₀ hb.2 z.1
  have hinj : Set.InjOn Φ (F : Set ((Fin n → ZMod 2) → ZMod 2)) := by
    intro b₁ hb₁ b₂ hb₂ hΦ
    rw [Finset.mem_coe, Finset.mem_filter, mem_bentFunctions_iff] at hb₁ hb₂
    refine eq_of_max_algDegree_le_of_eqOn_hammingBall_cosets (r := n / 2) (by omega)
      (max_le (algDegree_le_half_of_isBent hn hb₁.1) (algDegree_le_half_of_isBent hn hb₂.1)) ?_
    intro y hy v
    exact congr_fun (congr_fun hΦ ⟨embedFace n y, embedFace_mem_recoveryFaceBall hy⟩) v
  calc F.card ≤ PS.card := Finset.card_le_card_of_injOn Φ hmaps hinj
    _ = ∏ z : recoveryFaceBall n, (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦
          fourSignSum h = cosetSignSum n b₀ z.1).card := Fintype.card_piFinset _
    _ = ∏ z ∈ recoveryFaceBall n, (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦
          fourSignSum h = cosetSignSum n b₀ z).card :=
        Finset.prod_coe_sort (recoveryFaceBall n)
          (fun z ↦ (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦
            fourSignSum h = cosetSignSum n b₀ z).card)
    _ = ∏ z ∈ recoveryFaceBall n, ((if |cosetSignSum n b₀ z| = 2 then 4 else 1) *
          (if cosetSignSum n b₀ z = 0 then 6 else 1)) :=
        Finset.prod_congr rfl fun z _ ↦
          card_fourSignSum_eq_mul_ite_of_mem (cosetSignSum_mem n b₀ z)
    _ = 4 ^ ((recoveryFaceBall n).filter fun z ↦ |cosetSignSum n b₀ z| = 2).card *
          6 ^ ((recoveryFaceBall n).filter fun z ↦ cosetSignSum n b₀ z = 0).card := by
        rw [Finset.prod_mul_distrib, prod_ite_const_one, prod_ite_const_one]

/-- Exact integer eighth-power monotonicity inequality: if $2 k_2 \le Q$ and
$4 k_0 \le 3 (Q - k_2)$, then $(4^{k_2} 6^{k_0})^8 \le 4^{4 Q} 6^{3 Q}$. -/
theorem pow_eight_four_pow_mul_six_pow_le {k₂ k₀ Q : ℕ}
    (hk₂ : 2 * k₂ ≤ Q) (hk₀ : 4 * k₀ ≤ 3 * (Q - k₂)) :
    (4 ^ k₂ * 6 ^ k₀) ^ 8 ≤ 4 ^ (4 * Q) * 6 ^ (3 * Q) := by
  have hk0_mul : 8 * k₀ ≤ 3 * Q + 3 * (Q - 2 * k₂) := by omega
  have h6_le : 6 ^ (8 * k₀) ≤ 6 ^ (3 * Q) * (6 ^ 3) ^ (Q - 2 * k₂) := by
    calc 6 ^ (8 * k₀) ≤ 6 ^ (3 * Q + 3 * (Q - 2 * k₂)) := Nat.pow_le_pow_right (by decide) hk0_mul
      _ = 6 ^ (3 * Q) * (6 ^ 3) ^ (Q - 2 * k₂) := by rw [pow_add, pow_mul 6 3 (Q - 2 * k₂)]
  have h216_le_256 : (6 ^ 3) ^ (Q - 2 * k₂) ≤ 4 ^ (4 * (Q - 2 * k₂)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 6 ^ 3 ≤ 4 ^ 4) (Q - 2 * k₂)
  calc (4 ^ k₂ * 6 ^ k₀) ^ 8
      = 4 ^ (8 * k₂) * 6 ^ (8 * k₀) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k₂ 8, mul_comm k₀ 8]
    _ ≤ 4 ^ (8 * k₂) * (6 ^ (3 * Q) * 4 ^ (4 * (Q - 2 * k₂))) :=
        Nat.mul_le_mul_left _ (h6_le.trans (Nat.mul_le_mul_left _ h216_le_256))
    _ = 4 ^ (8 * k₂ + 4 * (Q - 2 * k₂)) * 6 ^ (3 * Q) := by
        rw [← mul_assoc, mul_comm (4 ^ (8 * k₂)) (6 ^ (3 * Q)), mul_assoc, ← pow_add, mul_comm]
    _ = 4 ^ (4 * Q) * 6 ^ (3 * Q) := by rw [show 8 * k₂ + 4 * (Q - 2 * k₂) = 4 * Q by omega]

/-- Real fractional-exponent monotonicity bound: if $2 k_2 \le Q$ and $4 k_0 \le 3 (Q - k_2)$, then
$4^{k_2} 6^{k_0} \le 4^{Q / 2} 6^{3 Q / 8}$. -/
theorem four_pow_mul_six_pow_le_rpow {k₂ k₀ Q : ℕ}
    (hk₂ : 2 * k₂ ≤ Q) (hk₀ : 4 * k₀ ≤ 3 * (Q - k₂)) :
    ((4 ^ k₂ * 6 ^ k₀ : ℕ) : ℝ) ≤
      (4 : ℝ) ^ ((Q : ℝ) / 2) * (6 : ℝ) ^ (3 * (Q : ℝ) / 8) := by
  have h8 : (((4 ^ k₂ * 6 ^ k₀ : ℕ) : ℝ)) ^ 8 ≤
      ((4 : ℝ) ^ ((Q : ℝ) / 2) * (6 : ℝ) ^ (3 * (Q : ℝ) / 8)) ^ 8 := by
    have hRHS : ((4 : ℝ) ^ ((Q : ℝ) / 2) * (6 : ℝ) ^ (3 * (Q : ℝ) / 8)) ^ 8 =
        (4 : ℝ) ^ (4 * Q) * (6 : ℝ) ^ (3 * Q) := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_mul_natCast (by positivity)]
      have he1 : (Q : ℝ) / 2 * (8 : ℕ) = ((4 * Q : ℕ) : ℝ) := by push_cast; ring
      have he2 : 3 * (Q : ℝ) / 8 * (8 : ℕ) = ((3 * Q : ℕ) : ℝ) := by push_cast; ring
      rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
    rw [hRHS]; exact_mod_cast pow_eight_four_pow_mul_six_pow_le hk₂ hk₀
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h8

/-- For $n \ge 4$ and any $g' : \mathbb{F}_2^{n-2} \to \mathbb{F}_2$, the fiber of canonical bent
representatives in `canonicalBentReps n` with `dualFaceRestriction b = g'` has cardinality at most
$4^{Q_n / 2} 6^{3 Q_n / 8}$. -/
theorem card_filter_canonicalBentReps_dualFaceRestriction_le {n : ℕ} (hn : 4 ≤ n)
    (g' : (Fin (n - 2) → ZMod 2) → ZMod 2) :
    (((canonicalBentReps n).filter fun b ↦ dualFaceRestriction b = g').card : ℝ) ≤
      (4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) *
        (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8) := by
  classical
  by_cases hne : ((canonicalBentReps n).filter fun b ↦ dualFaceRestriction b = g').Nonempty
  · rcases hne with ⟨b₀, hb₀⟩
    rw [Finset.mem_filter, mem_canonicalBentReps_iff] at hb₀
    rcases hb₀ with ⟨⟨hb₀_bent, hk₂, hk₀⟩, rfl⟩
    have hsub :
        ((canonicalBentReps n).filter fun b ↦ dualFaceRestriction b = dualFaceRestriction b₀) ⊆
        ((bentFunctions n).filter fun b ↦ dualFaceRestriction b = dualFaceRestriction b₀) :=
      Finset.filter_subset_filter _ (canonicalBentReps_subset_bentFunctions n)
    have hnat := (Finset.card_le_card hsub).trans
      (card_filter_bentFunctions_dualFaceRestriction_le hn hb₀_bent)
    exact (Nat.cast_le.mpr hnat).trans (four_pow_mul_six_pow_le_rpow hk₂ hk₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]; positivity

/-- For $n \ge 4$, the number of canonical bent representatives satisfies
$|\mathrm{canonicalBentReps}\,n| \le T_n 4^{Q_n / 2} 6^{3 Q_n / 8}$. -/
theorem card_canonicalBentReps_le_real {n : ℕ} (hn : 4 ≤ n) :
    ((canonicalBentReps n).card : ℝ) ≤
      (dualRestrictionBound n : ℝ) * (4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) *
        (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8) := by
  classical
  have hdecomp := Finset.card_eq_sum_card_image dualFaceRestriction (canonicalBentReps n)
  have himg_le : ((canonicalBentReps n).image dualFaceRestriction).card ≤ dualRestrictionBound n :=
    card_image_dualFaceRestriction_le_dualRestrictionBound hn (canonicalBentReps n)
      fun _ hb ↦ (mem_canonicalBentReps_iff.mp hb).1
  rw [hdecomp, Nat.cast_sum]
  calc
    (∑ g' ∈ (canonicalBentReps n).image dualFaceRestriction,
        (((canonicalBentReps n).filter fun b ↦ dualFaceRestriction b = g').card : ℝ))
      ≤ ∑ _g' ∈ (canonicalBentReps n).image dualFaceRestriction,
          ((4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) *
            (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8)) :=
        Finset.sum_le_sum fun g' _ ↦ card_filter_canonicalBentReps_dualFaceRestriction_le hn g'
    _ = (((canonicalBentReps n).image dualFaceRestriction).card : ℝ) *
          ((4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) *
            (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (dualRestrictionBound n : ℝ) * (4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) *
          (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr himg_le) (by positivity)

/-- **Explicit Finite-$n$ Upper Bound on the Number of Bent Functions**: for all $n \ge 4$,
$N_n \le 2^{n^2 + 2n + 1} T_n 4^{Q_n / 2} 6^{3 Q_n / 8}$, where
$T_n = \mathrm{dualRestrictionBound}\,n = 2^{Q_n}$ and
$Q_n = \mathrm{recoveryBallCard}\,n = \sum_{i=0}^{n/2} \binom{n-2}{i}$. -/
theorem numBentFunctions_le_explicit_real {n : ℕ} (hn : 4 ≤ n) :
    (numBentFunctions n : ℝ) ≤
      (2 : ℝ) ^ (n ^ 2 + 2 * n + 1) * (dualRestrictionBound n : ℝ) *
        (4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) *
          (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8) := by
  have h1 : (numBentFunctions n : ℝ) ≤
      (2 : ℝ) ^ (n ^ 2 + 2 * n + 1) * ((canonicalBentReps n).card : ℝ) := by
    exact_mod_cast numBentFunctions_le_mul_card_canonicalBentReps hn
  calc (numBentFunctions n : ℝ)
      ≤ (2 : ℝ) ^ (n ^ 2 + 2 * n + 1) * ((canonicalBentReps n).card : ℝ) := h1
    _ ≤ (2 : ℝ) ^ (n ^ 2 + 2 * n + 1) * ((dualRestrictionBound n : ℝ) *
          (4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) *
            (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_left (card_canonicalBentReps_le_real hn) (by positivity)
    _ = (2 : ℝ) ^ (n ^ 2 + 2 * n + 1) * (dualRestrictionBound n : ℝ) *
          (4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) *
            (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8) := by ring

/-! ### Part 3: Asymptotic Upper Bounds on $N_n$ and $\log_2 N_n$ -/

/-- The product $T_n \cdot 4^{Q_n / 2}$ simplifies to $2^{2 Q_n}$. -/
theorem dualRestrictionBound_mul_four_rpow_half (n : ℕ) :
    (dualRestrictionBound n : ℝ) * (4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) =
      (2 : ℝ) ^ (2 * (recoveryBallCard n : ℝ)) := by
  rw [dualRestrictionBound_def, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  have h4 : (4 : ℝ) ^ ((recoveryBallCard n : ℝ) / 2) = (2 : ℝ) ^ (recoveryBallCard n : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [h4, ← Real.rpow_add (by positivity), two_mul]

/-- Explicit finite-$n$ bound in simplified form: for all $n \ge 4$,
$N_n \le 2^{n^2 + 2n + 1} \cdot 2^{2 Q_n} \cdot 6^{3 Q_n / 8}$. -/
theorem numBentFunctions_le_two_pow_mul_six_rpow {n : ℕ} (hn : 4 ≤ n) :
    (numBentFunctions n : ℝ) ≤
      (2 : ℝ) ^ (n ^ 2 + 2 * n + 1) * (2 : ℝ) ^ (2 * (recoveryBallCard n : ℝ)) *
        (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8) := by
  have h := numBentFunctions_le_explicit_real hn
  rw [mul_assoc ((2 : ℝ) ^ (n ^ 2 + 2 * n + 1)) (dualRestrictionBound n : ℝ),
    dualRestrictionBound_mul_four_rpow_half] at h
  exact h

/-- Explicit non-negative $O(n^{-1/2})$ relative error term in the main upper bound on the number
of bent functions. -/
noncomputable def bentBoundError (n : ℕ) : ℝ :=
  if n < 4 then 35
  else 3 * (2 + 3 * Real.logb 2 6 / 8) / (2 * Real.sqrt ((n : ℝ) - 1)) +
    ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ ((n : ℝ) - 2)

/-- Definitional unfolding of `bentBoundError`. -/
theorem bentBoundError_def (n : ℕ) :
    bentBoundError n =
      if n < 4 then 35
      else 3 * (2 + 3 * Real.logb 2 6 / 8) / (2 * Real.sqrt ((n : ℝ) - 1)) +
        ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ ((n : ℝ) - 2) := rfl

private theorem logb_two_six_pos : 0 < Real.logb 2 6 := Real.logb_pos (by norm_num) (by norm_num)

/-- `bentBoundError n` is non-negative for all $n \in \mathbb{N}$. -/
theorem bentBoundError_nonneg (n : ℕ) : 0 ≤ bentBoundError n := by
  rw [bentBoundError_def]; split_ifs with h
  · norm_num
  · have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp h
      linarith
    have hlog : 0 < Real.logb 2 6 := logb_two_six_pos; positivity

private theorem add_three_cube_le_sixty_four_mul_two_pow (k : ℕ) :
    (k + 3) ^ 3 ≤ 64 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have hstep : (k + 1 + 1 + 3) ^ 3 ≤ 2 * (k + 1 + 3) ^ 3 := by
        calc (k + 1 + 1 + 3) ^ 3 = k ^ 3 + 15 * k ^ 2 + 75 * k + 125 := by ring
          _ ≤ 2 * k ^ 3 + 24 * k ^ 2 + 96 * k + 128 := by omega
          _ = 2 * (k + 1 + 3) ^ 3 := by ring
      calc (k + 1 + 1 + 3) ^ 3 ≤ 2 * (k + 1 + 3) ^ 3 := hstep
        _ ≤ 2 * (64 * 2 ^ (k + 1)) := Nat.mul_le_mul_left 2 ih
        _ = 64 * 2 ^ (k + 1 + 1) := by rw [pow_succ']; ring

/-- The error sequence `bentBoundError` tends to $0$ as $n \to \infty$. -/
theorem tendsto_bentBoundError : Filter.Tendsto bentBoundError Filter.atTop (nhds 0) := by
  have hsqrt_atTop :
      Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) - 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2)
      (Real.tendsto_sqrt_atTop.comp
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))
  have hterm1 :
      Filter.Tendsto
        (fun n : ℕ ↦ 3 * (2 + 3 * Real.logb 2 6 / 8) / (2 * Real.sqrt ((n : ℝ) - 1)))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hsqrt_atTop
  have hterm2_upper :
      Filter.Tendsto (fun n : ℕ ↦ (64 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hterm2 :
      Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ ((n : ℝ) - 2))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hterm2_upper
      (Filter.Eventually.of_forall fun n ↦ by positivity)
      (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hpow : (2 : ℝ) ^ ((n : ℝ) - 2) = (2 : ℝ) ^ (n - 2) := by
      rw [← Nat.cast_two, ← Nat.cast_sub hn, Real.rpow_natCast]
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcube : ((n : ℝ) + 1) ^ 3 ≤ 64 * (2 : ℝ) ^ (n - 2) := by
      have hnat := add_three_cube_le_sixty_four_mul_two_pow (n - 2)
      rw [show n - 2 + 3 = n + 1 by omega] at hnat; exact_mod_cast hnat
    nlinarith
  have hsum :
      Filter.Tendsto (fun n : ℕ ↦
        3 * (2 + 3 * Real.logb 2 6 / 8) / (2 * Real.sqrt ((n : ℝ) - 1)) +
          ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ ((n : ℝ) - 2)) Filter.atTop (nhds 0) := by
    simpa using hterm1.add hterm2
  refine hsum.congr' (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  rw [bentBoundError_def]; split_ifs with h <;> [omega; rfl]

private theorem numBentFunctions_le_two_pow_two_pow (n : ℕ) :
    numBentFunctions n ≤ 2 ^ (2 ^ n) := by
  calc numBentFunctions n
      ≤ (Finset.univ : Finset ((Fin n → ZMod 2) → ZMod 2)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ (2 ^ n) := by simp [Fintype.card_pi, ZMod.card]

private theorem rpow_six_eq_rpow_two (x : ℝ) : (6 : ℝ) ^ x = (2 : ℝ) ^ (Real.logb 2 6 * x) := by
  have h6 : (6 : ℝ) = (2 : ℝ) ^ Real.logb 2 6 :=
    (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
  conv_lhs => rw [h6]
  rw [← Real.rpow_mul (by positivity)]

/-- **Main Asymptotic Upper Bound on the Number of Bent Functions**: for every even $n \in
\mathbb{N}$, $N_n \le 6^{3 \cdot 2^{n-6}} 2^{2^{n-2}(1 + \mathrm{bentBoundError}(n))}$, where
$\mathrm{bentBoundError}(n) \to 0$ as $n \to \infty$. -/
theorem numBentFunctions_le_main_asymp (n : ℕ) (heven : Even n) :
    (numBentFunctions n : ℝ) ≤
      (6 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 6)) *
        (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) - 2) * (1 + bentBoundError n)) := by
  by_cases hn4 : n < 4
  · have hbent_le : (numBentFunctions n : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) := by
      have h1 : numBentFunctions n ≤ 2 ^ (2 ^ 3) :=
        (numBentFunctions_le_two_pow_two_pow n).trans
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : (numBentFunctions n : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by exact_mod_cast h1
      rwa [← Real.rpow_natCast] at h2
    have h6_ge : (1 : ℝ) ≤ (6 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 6)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h2_ge : (2 : ℝ) ^ (8 : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) - 2) * (1 + bentBoundError n)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have herr : bentBoundError n = 35 := by rw [bentBoundError_def]; split_ifs; rfl
      rw [herr]
      have hpow_ge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - 2) := by
        calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((n : ℝ) - 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith
    calc (numBentFunctions n : ℝ) ≤ 1 * (2 : ℝ) ^ (8 : ℝ) := by linarith
      _ ≤ (6 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 6)) *
            (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) - 2) * (1 + bentBoundError n)) :=
          mul_le_mul h6_ge h2_ge (by positivity) (by positivity)
  · push Not at hn4
    rcases heven.exists_two_nsmul with ⟨m, hnm⟩
    rw [smul_eq_mul] at hnm; have hm2 : 2 ≤ m := by omega
    have hpow2 : (2 : ℝ) ^ ((n : ℝ) - 2) = 2 * (2 : ℝ) ^ ((n : ℝ) - 3) := by
      rw [show (n : ℝ) - 2 = ((n : ℝ) - 3) + 1 by ring,
        Real.rpow_add (by positivity), Real.rpow_one]; ring
    have hQ_le : (recoveryBallCard n : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) - 3) +
          (2 : ℝ) ^ ((n : ℝ) - 2) * (3 / (2 * Real.sqrt ((n : ℝ) - 1))) := by
      have hQ := recoveryBallCard_two_mul_le_real hm2; rw [← hnm] at hQ
      have h2m1 : 2 * (m : ℝ) - 1 = (n : ℝ) - 1 := by
        have : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hnm
        linarith
      have hpow3 : (2 : ℝ) ^ (n - 3) = (2 : ℝ) ^ ((n : ℝ) - 3) := by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
      rw [h2m1, hpow3] at hQ
      have hQ_eq : (2 : ℝ) ^ ((n : ℝ) - 3) * (1 + 3 / Real.sqrt ((n : ℝ) - 1)) =
          (2 : ℝ) ^ ((n : ℝ) - 3) +
            (2 : ℝ) ^ ((n : ℝ) - 2) * (3 / (2 * Real.sqrt ((n : ℝ) - 1))) := by rw [hpow2]; ring
      rwa [hQ_eq] at hQ
    have hexp_explicit := numBentFunctions_le_two_pow_mul_six_rpow hn4
    have hLHS_eq :
        (2 : ℝ) ^ (n ^ 2 + 2 * n + 1) * (2 : ℝ) ^ (2 * (recoveryBallCard n : ℝ)) *
          (6 : ℝ) ^ (3 * (recoveryBallCard n : ℝ) / 8) =
        (2 : ℝ) ^ (((n : ℝ) + 1) ^ 2 +
          (2 + 3 * Real.logb 2 6 / 8) * (recoveryBallCard n : ℝ)) := by
      rw [rpow_six_eq_rpow_two, ← Real.rpow_natCast (2 : ℝ) (n ^ 2 + 2 * n + 1),
        ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      congr 1; push_cast; ring
    have hRHS_eq :
        (6 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 6)) *
          (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) - 2) * (1 + bentBoundError n)) =
        (2 : ℝ) ^ ((3 * Real.logb 2 6 / 8) * (2 : ℝ) ^ ((n : ℝ) - 3) +
          (2 : ℝ) ^ ((n : ℝ) - 2) * (1 + bentBoundError n)) := by
      rw [rpow_six_eq_rpow_two, ← Real.rpow_add (by positivity)]; congr 1
      have hpow6 : (2 : ℝ) ^ ((n : ℝ) - 6) = (2 : ℝ) ^ ((n : ℝ) - 3) / 8 := by
        rw [show (n : ℝ) - 6 = ((n : ℝ) - 3) - 3 by ring, Real.rpow_sub (by positivity)]; norm_num
      rw [hpow6]; ring
    rw [hLHS_eq] at hexp_explicit; rw [hRHS_eq]
    refine hexp_explicit.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hpos_c : 0 ≤ 2 + 3 * Real.logb 2 6 / 8 := by have := logb_two_six_pos; positivity
    have herr_def : bentBoundError n =
        3 * (2 + 3 * Real.logb 2 6 / 8) / (2 * Real.sqrt ((n : ℝ) - 1)) +
          ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ ((n : ℝ) - 2) := by
      rw [bentBoundError_def]; split_ifs with h <;> [omega; rfl]
    have herr : (2 : ℝ) ^ ((n : ℝ) - 2) * bentBoundError n =
        (2 : ℝ) ^ ((n : ℝ) - 2) *
          (3 * (2 + 3 * Real.logb 2 6 / 8) / (2 * Real.sqrt ((n : ℝ) - 1))) +
          ((n : ℝ) + 1) ^ 2 := by rw [herr_def, mul_add, mul_div_cancel₀ _ (by positivity)]
    have hmul_Q := mul_le_mul_of_nonneg_left hQ_le hpos_c
    have hident :
        ((n : ℝ) + 1) ^ 2 + (2 + 3 * Real.logb 2 6 / 8) *
          ((2 : ℝ) ^ ((n : ℝ) - 3) +
            (2 : ℝ) ^ ((n : ℝ) - 2) * (3 / (2 * Real.sqrt ((n : ℝ) - 1)))) =
        (3 * Real.logb 2 6 / 8) * (2 : ℝ) ^ ((n : ℝ) - 3) +
          (2 : ℝ) ^ ((n : ℝ) - 2) * (1 + bentBoundError n) := by
      rw [mul_add, mul_add ((2 : ℝ) ^ ((n : ℝ) - 2)), mul_one, herr, hpow2]; ring
    linarith

/-- Existential $o(1)$ formulation of the main upper bound on the number of bent functions:
there exists a sequence $\varepsilon : \mathbb{N} \to \mathbb{R}$ with $\varepsilon(n) \to 0$ as
$n \to \infty$ such that
$N_n \le 6^{3 \cdot 2^{n-6}} 2^{2^{n-2}(1 + \varepsilon(n))}$ for all even $n$. -/
theorem exists_tendsto_zero_numBentFunctions_le :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, Even n → (numBentFunctions n : ℝ) ≤
        (6 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 6)) *
          (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) - 2) * (1 + ε n)) :=
  ⟨bentBoundError, tendsto_bentBoundError, numBentFunctions_le_main_asymp⟩

private theorem three_mul_logb_two_six_lt_eight : 3 * Real.logb 2 6 < 8 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, mul_div_assoc', div_lt_iff₀ hlog2_pos]
  have hLHS : (3 : ℝ) * Real.log 6 = Real.log ((6 : ℝ) ^ (3 : ℕ)) := by
    rw [Real.log_pow]; push_cast; rfl
  have hRHS : (8 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (8 : ℕ)) := by
    rw [Real.log_pow]; push_cast; rfl
  rw [hLHS, hRHS]; exact Real.log_lt_log (by positivity) (by norm_num)

/-- Base comparison inequality in $\mathbb{R}$ with relative error term $\varepsilon \ge 0$:
$6^{3 \cdot 2^{n-6}} 2^{2^{n-2}(1 + \varepsilon)} < 2^{3 \cdot 2^{n-3}(1 + \varepsilon)}$ for all
$n \in \mathbb{N}$ and $\varepsilon \ge 0$. -/
theorem six_rpow_mul_two_rpow_lt_two_rpow (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (6 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 6)) *
      (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) - 2) * (1 + ε)) <
      (2 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 3) * (1 + ε)) := by
  have hLHS :
      (6 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 6)) *
        (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) - 2) * (1 + ε)) =
      (2 : ℝ) ^ ((2 + 3 * Real.logb 2 6 / 8 + 2 * ε) * (2 : ℝ) ^ ((n : ℝ) - 3)) := by
    rw [rpow_six_eq_rpow_two, ← Real.rpow_add (by positivity)]; congr 1
    have hpow6 : (2 : ℝ) ^ ((n : ℝ) - 6) = (2 : ℝ) ^ ((n : ℝ) - 3) / 8 := by
      rw [show (n : ℝ) - 6 = ((n : ℝ) - 3) - 3 by ring, Real.rpow_sub (by positivity)]; norm_num
    have hpow2 : (2 : ℝ) ^ ((n : ℝ) - 2) = 2 * (2 : ℝ) ^ ((n : ℝ) - 3) := by
      rw [show (n : ℝ) - 2 = ((n : ℝ) - 3) + 1 by ring,
        Real.rpow_add (by positivity), Real.rpow_one]; ring
    rw [hpow6, hpow2]; ring
  rw [hLHS]; refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
  have hlt3 : 2 + 3 * Real.logb 2 6 / 8 < 3 := by
    have h := three_mul_logb_two_six_lt_eight; linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - 3) := by positivity
  nlinarith

/-- **Abstract Asymptotic Upper Bound on the Number of Bent Functions**: for every even $n$,
$N_n < 2^{3 \cdot 2^{n-3}(1 + \mathrm{bentBoundError}(n))}$, where
$\mathrm{bentBoundError}(n) \to 0$ as $n \to \infty$. -/
theorem numBentFunctions_lt_abstract_asymp (n : ℕ) (heven : Even n) :
    (numBentFunctions n : ℝ) <
      (2 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 3) * (1 + bentBoundError n)) :=
  (numBentFunctions_le_main_asymp n heven).trans_lt
    (six_rpow_mul_two_rpow_lt_two_rpow n (bentBoundError_nonneg n))

/-- Existential $o(1)$ formulation of the Abstract upper bound: there exists a sequence
$\varepsilon : \mathbb{N} \to \mathbb{R}$ with $\varepsilon(n) \to 0$ as $n \to \infty$ such that
$N_n < 2^{3 \cdot 2^{n-3}(1 + \varepsilon(n))}$ for all even $n$. -/
theorem exists_tendsto_zero_numBentFunctions_lt :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, Even n → (numBentFunctions n : ℝ) <
        (2 : ℝ) ^ (3 * (2 : ℝ) ^ ((n : ℝ) - 3) * (1 + ε n)) :=
  ⟨bentBoundError, tendsto_bentBoundError, numBentFunctions_lt_abstract_asymp⟩

/-- **Introduction Logarithmic Upper Bound on the Number of Bent Functions**: for every even $n$,
$\log_2 N_n \le 3 \cdot 2^{n-3}(1 + \mathrm{bentBoundError}(n))$, where
$\mathrm{bentBoundError}(n) \to 0$ as $n \to \infty$. -/
theorem logb_two_numBentFunctions_le_intro_asymp (n : ℕ) (heven : Even n) :
    Real.logb 2 (numBentFunctions n : ℝ) ≤
      3 * (2 : ℝ) ^ ((n : ℝ) - 3) * (1 + bentBoundError n) := by
  rcases heven.exists_two_nsmul with ⟨m, hnm⟩; rw [smul_eq_mul] at hnm
  have hpos : (0 : ℝ) < (numBentFunctions n : ℝ) := by
    rw [hnm]; exact_mod_cast numBentFunctions_two_mul_pos m
  have hle := (numBentFunctions_lt_abstract_asymp n heven).le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle
  rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog

/-- Existential $o(1)$ formulation of the Introduction logarithmic upper bound: there exists a
sequence $\varepsilon : \mathbb{N} \to \mathbb{R}$ with $\varepsilon(n) \to 0$ as $n \to \infty$
such that $\log_2 N_n \le 3 \cdot 2^{n-3}(1 + \varepsilon(n))$ for all even $n$. -/
theorem exists_tendsto_zero_logb_two_numBentFunctions_le :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, Even n → Real.logb 2 (numBentFunctions n : ℝ) ≤
        3 * (2 : ℝ) ^ ((n : ℝ) - 3) * (1 + ε n) :=
  ⟨bentBoundError, tendsto_bentBoundError, logb_two_numBentFunctions_le_intro_asymp⟩

end Papers.arxiv_2107_14583
