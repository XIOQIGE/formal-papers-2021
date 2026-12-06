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

public import PaperLib.Combinatorics.BooleanFunction.BentDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic

/-!
# Algebraic Degree, Möbius Transform, Hamming Ball Recovery, and Asymptotic Bounds

Formalizes the Boolean polynomial / Möbius transform framework, Hamming ball uniqueness and
recovery (Lemma 2), coordinate-face restriction degree bounds, and asymptotic binomial estimates
for $Q_n$ and $T_n$ from Vladimir N. Potapov, *"An Upper Bound on the Number of Bent Functions"*
(`arXiv:2107.14583v1`).

## Main declarations

- `Papers.arxiv_2107_14583.vecSupport`, `Papers.arxiv_2107_14583.vecSupportEquiv`: support
  finset of a vector $x \in \mathbb{F}_2^n$ and the canonical equivalence
  $(\mathrm{Fin}\,n \to \mathbb{Z}/2\mathbb{Z}) \simeq \mathrm{Finset}(\mathrm{Fin}\,n)$.
- `Papers.arxiv_2107_14583.subcubeFace`, `Papers.arxiv_2107_14583.card_subcubeFace`: the face
  $\Gamma_y$ containing $\bar{0}$, $y$, and all vectors between $\bar{0}$ and $y$, with cardinality
  $2^{\mathrm{wt}(y)}$.
- `Papers.arxiv_2107_14583.moebiusTransform`,
  `Papers.arxiv_2107_14583.moebiusTransform_moebiusTransform`,
  `Papers.arxiv_2107_14583.eval_moebius_poly`: the Boolean Möbius transform
  $M[f](y) = \bigoplus_{x \in \Gamma_y} f(x)$, its involutivity $M[M[f]] = f$, and the algebraic
  normal form polynomial expansion
  $f(x) = \bigoplus_{y \in \mathbb{F}_2^n} M[f](y) \prod_{i=1}^n x_i^{y_i}$.
- `Papers.arxiv_2107_14583.hammingWeight`, `Papers.arxiv_2107_14583.hammingBall`,
  `Papers.arxiv_2107_14583.card_hammingBall`: Hamming weight $\mathrm{wt}(z)$ and the Hamming
  ball $B_r = \{x \in \mathbb{F}_2^n : \mathrm{wt}(x) \le r\}$ of cardinality
  $\sum_{i=0}^r \binom{n}{i}$.
- `Papers.arxiv_2107_14583.algDegree`, `Papers.arxiv_2107_14583.algDegree_le_iff`,
  `Papers.arxiv_2107_14583.eq_of_max_algDegree_le_of_eqOn_hammingBall`,
  `Papers.arxiv_2107_14583.restrictHammingBallEquiv`,
  `Papers.arxiv_2107_14583.card_algDegree_le`: algebraic degree $\deg(f)$, recovery of
  degree-$\le r$ Boolean functions from their restriction to $B_r$, the restriction equivalence
  onto $B_d \to \mathbb{Z}/2\mathbb{Z}$, and the exact count $2^{\sum_{i=0}^d \binom{n}{i}}$.
- `Papers.arxiv_2107_14583.embedFace`,
  `Papers.arxiv_2107_14583.moebiusTransform_comp_embedFace`,
  `Papers.arxiv_2107_14583.algDegree_comp_embedFace_le`: coordinate embedding of the
  $(n-2)$-dimensional face $\Gamma_{n-2}$ and monotonicity of algebraic degree under restriction.
- `Papers.arxiv_2107_14583.recoveryBallCard`, `Papers.arxiv_2107_14583.dualRestrictionBound`,
  `Papers.arxiv_2107_14583.sum_range_choose_half_even`,
  `Papers.arxiv_2107_14583.recoveryBallCard_two_mul`,
  `Papers.arxiv_2107_14583.mul_centralBinom_sq_le_two_pow`,
  `Papers.arxiv_2107_14583.recoveryBallCard_two_mul_le_real`,
  `Papers.arxiv_2107_14583.tendsto_recoveryBallCard_div_two_pow`,
  `Papers.arxiv_2107_14583.six_pow_three_mul_two_pow_lt`,
  `Papers.arxiv_2107_14583.two_add_three_mul_logb_two_six_div_eight_lt_three`: the recovery ball
  size $Q_n = \sum_{i=0}^{n/2} \binom{n-2}{i} = 2^{n-3}(1 + o(1))$, dual restriction count
  $T_n = 2^{Q_n}$, central binomial coefficient upper bound, and base-2 exponent comparison
  $6^{3 \cdot 2^{n-6}} 2^{2^{n-2}} < 2^{3 \cdot 2^{n-3}}$.

## Source correspondence

- Section 1, lines 98–114 & Equation (1) (``): `vecSupport`, `subcubeFace`,
  `moebiusTransform`, `moebiusTransform_moebiusTransform`, `eval_moebius_poly`, `algDegree`,
  `card_algDegree_le`.
- Section 1, lines 118–120: `sum_range_choose_half_even`.
- Section 2, lines 166–186 (Lemma 2): `hammingWeight`, `hammingBall`, `card_hammingBall`,
  `eq_of_max_algDegree_le_of_eqOn_hammingBall`, `restrictHammingBallEquiv`.
- Section 3, lines 213–217 & 243–256: `embedFace`, `algDegree_comp_embedFace_le`,
  `recoveryBallCard`, `dualRestrictionBound`, `recoveryBallCard_two_mul`,
  `mul_centralBinom_sq_le_two_pow`, `recoveryBallCard_two_mul_le_real`,
  `tendsto_recoveryBallCard_div_two_pow`, `six_pow_three_mul_two_pow_lt`,
  `two_add_three_mul_logb_two_six_div_eight_lt_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_14583

/-! ### Support Finset and Subcube Faces $\Gamma_y$ -/

section SubcubeAndMoebius

private lemma zmod2_ne_zero_iff_eq_one {z : ZMod 2} : z ≠ 0 ↔ z = 1 := by
  revert z
  decide

private lemma zmod2_eq_zero_of_ne_one {z : ZMod 2} (h : z ≠ 1) : z = 0 := by
  fin_cases z <;> [rfl; exact absurd rfl h]

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | cases h

private lemma zmod2_two_pow_cast (k : ℕ) : ((2 ^ k : ℕ) : ZMod 2) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => decide
  | succ k => simp [show (2 : ZMod 2) = 0 by decide]

/-- Support finset $\{i \in \mathrm{Fin}\,n : x_i \neq 0\}$ of a Boolean vector
$x \in \mathbb{F}_2^n$. -/
def vecSupport {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

lemma vecSupport_def {n : ℕ} (x : Fin n → ZMod 2) :
    vecSupport x = Finset.univ.filter fun i ↦ x i ≠ 0 := rfl

@[simp, grind =]
lemma mem_vecSupport_iff {n : ℕ} {x : Fin n → ZMod 2} {i : Fin n} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by
  simp [vecSupport_def]

lemma mem_vecSupport_iff_eq_one {n : ℕ} {x : Fin n → ZMod 2} {i : Fin n} :
    i ∈ vecSupport x ↔ x i = 1 := by
  rw [mem_vecSupport_iff, zmod2_ne_zero_iff_eq_one]

@[simp, grind =]
lemma vecSupport_zero {n : ℕ} : vecSupport (0 : Fin n → ZMod 2) = ∅ := by
  ext i
  simp

/-- Canonical equivalence between Boolean vectors $x : \mathrm{Fin}\,n \to \mathbb{Z}/2\mathbb{Z}$
and their support finsets in $\mathrm{Finset}(\mathrm{Fin}\,n)$. -/
def vecSupportEquiv {n : ℕ} : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun := vecSupport
  invFun S i := if i ∈ S then 1 else 0
  left_inv x := by
    ext i
    by_cases hx : x i = 1
    · simp [hx]
    · have hx0 : x i = 0 := zmod2_eq_zero_of_ne_one hx
      simp [hx0]
  right_inv S := by
    ext i
    simp

lemma vecSupportEquiv_def {n : ℕ} :
    (vecSupportEquiv : (Fin n → ZMod 2) ≃ Finset (Fin n)).toFun = vecSupport := rfl

@[simp, grind =]
lemma vecSupportEquiv_apply {n : ℕ} (x : Fin n → ZMod 2) :
    vecSupportEquiv x = vecSupport x := rfl

@[simp, grind =]
lemma vecSupportEquiv_symm_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    vecSupportEquiv.symm S i = if i ∈ S then 1 else 0 := rfl

@[simp, grind =]
lemma vecSupport_vecSupportEquiv_symm {n : ℕ} (S : Finset (Fin n)) :
    vecSupport (vecSupportEquiv.symm S) = S :=
  vecSupportEquiv.apply_symm_apply S

/-- The subcube face $\Gamma_y \subseteq \mathbb{F}_2^n$ containing $\bar{0}$, $y$, and all vectors
between $\bar{0}$ and $y$, defined by
$\{x \in \mathbb{F}_2^n : \forall i, x_i \neq 0 \to y_i \neq 0\}$. -/
def subcubeFace {n : ℕ} (y : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦ ∀ i : Fin n, x i ≠ 0 → y i ≠ 0

lemma subcubeFace_def {n : ℕ} (y : Fin n → ZMod 2) :
    subcubeFace y = Finset.univ.filter fun x ↦ ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 := rfl

@[simp, grind =]
lemma mem_subcubeFace_iff {n : ℕ} {x y : Fin n → ZMod 2} :
    x ∈ subcubeFace y ↔ ∀ i : Fin n, x i ≠ 0 → y i ≠ 0 := by
  simp [subcubeFace_def]

/-- The zero vector $\bar{0}$ belongs to every subcube face $\Gamma_y$. -/
lemma zero_mem_subcubeFace {n : ℕ} (y : Fin n → ZMod 2) :
    (0 : Fin n → ZMod 2) ∈ subcubeFace y := by
  simp

/-- Every vector $y$ belongs to its own subcube face $\Gamma_y$. -/
lemma self_mem_subcubeFace {n : ℕ} (y : Fin n → ZMod 2) :
    y ∈ subcubeFace y := by
  simp

/-- A vector $x$ belongs to the subcube face $\Gamma_y$ if and only if its support is contained in
the support of $y$. -/
lemma mem_subcubeFace_iff_vecSupport_subset {n : ℕ} {x y : Fin n → ZMod 2} :
    x ∈ subcubeFace y ↔ vecSupport x ⊆ vecSupport y := by
  simp [Finset.subset_iff]

lemma subcubeFace_trans {n : ℕ} {x y z : Fin n → ZMod 2}
    (hxy : x ∈ subcubeFace y) (hyz : y ∈ subcubeFace z) :
    x ∈ subcubeFace z := by
  rw [mem_subcubeFace_iff_vecSupport_subset] at hxy hyz ⊢
  exact hxy.trans hyz

lemma eq_of_mem_subcubeFace_of_mem_subcubeFace {n : ℕ} {x y : Fin n → ZMod 2}
    (hxy : x ∈ subcubeFace y) (hyx : y ∈ subcubeFace x) :
    x = y := by
  apply vecSupportEquiv.injective
  rw [vecSupportEquiv_apply, vecSupportEquiv_apply]
  rw [mem_subcubeFace_iff_vecSupport_subset] at hxy hyx
  exact Finset.Subset.antisymm hxy hyx

/-- The cardinality of the subcube face $\Gamma_y$ equals $2^{|\mathrm{supp}(y)|}$. -/
theorem card_subcubeFace {n : ℕ} (y : Fin n → ZMod 2) :
    (subcubeFace y).card = 2 ^ (vecSupport y).card := by
  rw [← Finset.card_powerset (vecSupport y)]
  refine Finset.card_bij (fun x _ ↦ vecSupport x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_powerset.mpr (mem_subcubeFace_iff_vecSupport_subset.mp hx)
  · intro x₁ _ x₂ _ h
    exact vecSupportEquiv.injective h
  · intro S hS
    refine ⟨vecSupportEquiv.symm S, ?_, vecSupport_vecSupportEquiv_symm S⟩
    rw [mem_subcubeFace_iff_vecSupport_subset, vecSupport_vecSupportEquiv_symm]
    exact Finset.mem_powerset.mp hS

private lemma card_filter_subcubeFace_interval {n : ℕ} {x z : Fin n → ZMod 2}
    (hxz : x ∈ subcubeFace z) :
    (Finset.univ.filter fun y : Fin n → ZMod 2 ↦
      x ∈ subcubeFace y ∧ y ∈ subcubeFace z).card =
      2 ^ (vecSupport z \ vecSupport x).card := by
  rw [← Finset.card_powerset (vecSupport z \ vecSupport x)]
  have hsub : vecSupport x ⊆ vecSupport z := mem_subcubeFace_iff_vecSupport_subset.mp hxz
  refine Finset.card_bij (fun y _ ↦ vecSupport y \ vecSupport x) ?_ ?_ ?_
  · intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨_, hyz⟩
    rw [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff (mem_subcubeFace_iff_vecSupport_subset.mp hyz) le_rfl
  · intro y₁ hy₁ y₂ hy₂ heq
    have h₁ : vecSupport x ⊆ vecSupport y₁ :=
      mem_subcubeFace_iff_vecSupport_subset.mp (Finset.mem_filter.mp hy₁).2.1
    have h₂ : vecSupport x ⊆ vecSupport y₂ :=
      mem_subcubeFace_iff_vecSupport_subset.mp (Finset.mem_filter.mp hy₂).2.1
    apply vecSupportEquiv.injective
    rw [vecSupportEquiv_apply, vecSupportEquiv_apply,
      ← Finset.union_sdiff_of_subset h₁, ← Finset.union_sdiff_of_subset h₂, heq]
  · intro R hR
    rw [Finset.mem_powerset] at hR
    refine ⟨vecSupportEquiv.symm (vecSupport x ∪ R), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [mem_subcubeFace_iff_vecSupport_subset, vecSupport_vecSupportEquiv_symm]
        exact Finset.subset_union_left
      · rw [mem_subcubeFace_iff_vecSupport_subset, vecSupport_vecSupportEquiv_symm]
        exact Finset.union_subset hsub (hR.trans Finset.sdiff_subset)
    · rw [vecSupport_vecSupportEquiv_symm]
      exact Finset.union_sdiff_cancel_left
        (Finset.disjoint_left.mpr fun _ hi hr ↦ (Finset.mem_sdiff.mp (hR hr)).2 hi)

/-! ### Möbius Transform and Algebraic Normal Form Polynomial Expansion -/

/-- The Boolean Möbius transform $M[f](y) = \bigoplus_{x \in \Gamma_y} f(x)$ of a Boolean function
$f : \mathbb{F}_2^n \to \mathbb{F}_2$ (Equation (1)). -/
def moebiusTransform {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) : ZMod 2 :=
  ∑ x ∈ subcubeFace y, f x

lemma moebiusTransform_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    moebiusTransform f y = ∑ x ∈ subcubeFace y, f x := rfl

@[simp, grind =]
lemma moebiusTransform_zero {n : ℕ} :
    moebiusTransform (0 : (Fin n → ZMod 2) → ZMod 2) = 0 := by
  ext y
  simp [moebiusTransform_def]

lemma moebiusTransform_add {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    moebiusTransform (f + g) = moebiusTransform f + moebiusTransform g := by
  ext y
  simp [moebiusTransform_def, Finset.sum_add_distrib]

/-- The Boolean Möbius transform is an involution: $M[M[f]] = f$ for every Boolean function $f$. -/
@[simp, grind =]
theorem moebiusTransform_moebiusTransform {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    moebiusTransform (moebiusTransform f) = f := by
  ext z
  calc moebiusTransform (moebiusTransform f) z
      = ∑ y ∈ subcubeFace z, ∑ x ∈ subcubeFace y, f x := rfl
    _ = ∑ y ∈ subcubeFace z, ∑ x ∈ subcubeFace z, (if x ∈ subcubeFace y then f x else 0) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun hxy ↦ ⟨subcubeFace_trans hxy hy, hxy⟩, fun h ↦ h.2⟩
    _ = ∑ x ∈ subcubeFace z, ∑ y ∈ subcubeFace z, (if x ∈ subcubeFace y then f x else 0) :=
          Finset.sum_comm
    _ = ∑ x ∈ subcubeFace z,
          (((Finset.univ.filter fun y : Fin n → ZMod 2 ↦
            x ∈ subcubeFace y ∧ y ∈ subcubeFace z).card : ℕ) : ZMod 2) * f x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 3
          ext y
          simp [and_comm]
    _ = ∑ x ∈ subcubeFace z, if x = z then f x else 0 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [card_filter_subcubeFace_interval hx, zmod2_two_pow_cast]
          have hxz : vecSupport x ⊆ vecSupport z := mem_subcubeFace_iff_vecSupport_subset.mp hx
          have hcard0 : (vecSupport z \ vecSupport x).card = 0 ↔ x = z := by
            rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
            exact ⟨fun hzx ↦ eq_of_mem_subcubeFace_of_mem_subcubeFace hx
              (mem_subcubeFace_iff_vecSupport_subset.mpr hzx),
              fun h ↦ h ▸ le_rfl⟩
          split_ifs with h1 h2 h2
          · exact one_mul (f x)
          · exact absurd (hcard0.mp h1) h2
          · exact absurd (hcard0.mpr h2) h1
          · exact zero_mul (f x)
    _ = f z := by simp

private lemma prod_pow_val_eq_ite {n : ℕ} (x y : Fin n → ZMod 2) :
    (∏ i : Fin n, x i ^ (y i).val) = if y ∈ subcubeFace x then 1 else 0 := by
  split_ifs with hyx
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hy0 : y i = 0
    · rw [hy0]
      rfl
    · have hx0 : x i ≠ 0 := mem_subcubeFace_iff.mp hyx i hy0
      rw [zmod2_ne_zero_iff_eq_one.mp hx0, one_pow]
  · rw [mem_subcubeFace_iff] at hyx
    push Not at hyx
    rcases hyx with ⟨i, hyi, hxi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hy1 : y i = 1 := zmod2_ne_zero_iff_eq_one.mp hyi
    rw [hxi, hy1]
    rfl

/-- Polynomial (Algebraic Normal Form) representation of a Boolean function:
$f(x_1, \dots, x_n) = \bigoplus_{y \in \mathbb{F}_2^n} M[f](y) x_1^{y_1} \cdots x_n^{y_n}$. -/
theorem eval_moebius_poly {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    (∑ y : Fin n → ZMod 2, moebiusTransform f y * ∏ i : Fin n, x i ^ (y i).val) = f x := by
  simp_rw [prod_pow_val_eq_ite, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact congr_fun (moebiusTransform_moebiusTransform f) x

end SubcubeAndMoebius

/-! ### Hamming Weight, Hamming Ball $B_r$, Algebraic Degree, and Lemma 2 -/

section HammingAndDegree

/-- Hamming weight $\mathrm{wt}(z)$ of a vector $z \in \mathbb{F}_2^n$, defined as the number of
nonzero coordinates (units) in $z$. -/
def hammingWeight {n : ℕ} (z : Fin n → ZMod 2) : ℕ :=
  (vecSupport z).card

lemma hammingWeight_def {n : ℕ} (z : Fin n → ZMod 2) :
    hammingWeight z = (vecSupport z).card := rfl

@[simp, grind =]
lemma hammingWeight_zero {n : ℕ} :
    hammingWeight (0 : Fin n → ZMod 2) = 0 := by
  simp [hammingWeight_def]

lemma hammingWeight_le {n : ℕ} (z : Fin n → ZMod 2) :
    hammingWeight z ≤ n := by
  simpa [hammingWeight_def] using (vecSupport z).card_le_univ

lemma hammingWeight_le_of_mem_subcubeFace {n : ℕ} {x y : Fin n → ZMod 2}
    (hxy : x ∈ subcubeFace y) :
    hammingWeight x ≤ hammingWeight y :=
  Finset.card_le_card (mem_subcubeFace_iff_vecSupport_subset.mp hxy)

lemma hammingWeight_lt_of_mem_subcubeFace_of_ne {n : ℕ} {x y : Fin n → ZMod 2}
    (hxy : x ∈ subcubeFace y) (hne : x ≠ y) :
    hammingWeight x < hammingWeight y := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨mem_subcubeFace_iff_vecSupport_subset.mp hxy, ?_⟩)
  intro heq
  exact hne (vecSupportEquiv.injective heq)

/-- The Hamming ball $B_r = \{x \in \mathbb{F}_2^n : \mathrm{wt}(x) \le r\}$ of radius $r$ in
$\mathbb{F}_2^n$. -/
def hammingBall (n r : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦ hammingWeight x ≤ r

lemma hammingBall_def (n r : ℕ) :
    hammingBall n r = Finset.univ.filter fun x ↦ hammingWeight x ≤ r := rfl

@[simp, grind =]
lemma mem_hammingBall_iff {n r : ℕ} {x : Fin n → ZMod 2} :
    x ∈ hammingBall n r ↔ hammingWeight x ≤ r := by
  simp [hammingBall_def]

/-- The number of vectors in $\mathbb{F}_2^n$ of Hamming weight $i$ is $\binom{n}{i}$. -/
lemma card_filter_hammingWeight_eq (n i : ℕ) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ hammingWeight x = i).card = n.choose i := by
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard i).card = n.choose i := by
    simp
  rw [← hcard]
  refine Finset.card_bij (fun x _ ↦ vecSupport x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ h
    exact vecSupportEquiv.injective h
  · intro S hS
    refine ⟨vecSupportEquiv.symm S, ?_, vecSupportEquiv.apply_symm_apply S⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change (vecSupportEquiv (vecSupportEquiv.symm S)).card = i
    rw [vecSupportEquiv.apply_symm_apply]
    exact (Finset.mem_powersetCard.mp hS).2

/-- The cardinality of the Hamming ball $B_r \subseteq \mathbb{F}_2^n$ is
$\sum_{i=0}^r \binom{n}{i}$. -/
theorem card_hammingBall (n r : ℕ) :
    (hammingBall n r).card = ∑ i ∈ Finset.range (r + 1), n.choose i := by
  simp_rw [← card_filter_hammingWeight_eq n]
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    rw [Finset.mem_filter] at hxi hxj
    exact hxi.2.symm.trans hxj.2

/-- Identification of `moebiusTransform` with `BooleanFunction.anfCoeff` on `vecSupport`. -/
theorem moebiusTransform_eq_anfCoeff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (y : Fin n → ZMod 2) :
    moebiusTransform f y = BooleanFunction.anfCoeff f (vecSupport y) := by
  rw [moebiusTransform_def, BooleanFunction.anfCoeff_def]
  refine Finset.sum_bij (fun x _ ↦ vecSupport x) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_powerset.mpr (mem_subcubeFace_iff_vecSupport_subset.mp hx)
  · intro x₁ _ x₂ _ hEq
    exact vecSupportEquiv.injective hEq
  · intro T hT
    refine ⟨vecSupportEquiv.symm T, ?_, vecSupport_vecSupportEquiv_symm T⟩
    rw [mem_subcubeFace_iff_vecSupport_subset, vecSupport_vecSupportEquiv_symm]
    exact Finset.mem_powerset.mp hT
  · intro x _
    congr 1
    ext i
    by_cases hxi : x i = 0
    · simp [hxi]
    · have h1 : x i = 1 := zmod2_ne_zero_iff_eq_one.mp hxi
      simp [h1]

/-- Algebraic degree $\deg(f)$ of a Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$,
defined via the canonical `BooleanFunction.algebraicDegree` (equivalently, the maximum Hamming
weight of a vector $y$ with $M[f](y) \neq 0$). -/
noncomputable abbrev algDegree {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  BooleanFunction.algebraicDegree f

/-- Characterization of `algDegree f` as the supremum of Hamming weights of nonzero Möbius
coefficients $M[f](y) \neq 0$. -/
lemma algDegree_eq_sup_hammingWeight {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    algDegree f = (Finset.univ.filter fun y ↦ moebiusTransform f y ≠ 0).sup hammingWeight := by
  rw [algDegree, BooleanFunction.algebraicDegree_eq_sup_card_anfCoeff]
  apply le_antisymm
  · refine Finset.sup_le fun S hS ↦ ?_
    have hne : moebiusTransform f (vecSupportEquiv.symm S) ≠ 0 := by
      rw [moebiusTransform_eq_anfCoeff, vecSupport_vecSupportEquiv_symm]
      exact (Finset.mem_filter.mp hS).2
    have hwt : hammingWeight (vecSupportEquiv.symm S) = S.card := by
      rw [hammingWeight_def, vecSupport_vecSupportEquiv_symm]
    rw [← hwt]
    exact Finset.le_sup (f := hammingWeight)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  · refine Finset.sup_le fun y hy ↦ ?_
    have hne : BooleanFunction.anfCoeff f (vecSupport y) ≠ 0 := by
      rw [← moebiusTransform_eq_anfCoeff]
      exact (Finset.mem_filter.mp hy).2
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)

/-- The zero Boolean function has algebraic degree `0`. -/
lemma algDegree_zero {n : ℕ} :
    algDegree (0 : (Fin n → ZMod 2) → ZMod 2) = 0 :=
  BooleanFunction.algebraicDegree_zero

lemma algDegree_le_n {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    algDegree f ≤ n := by
  rw [algDegree_eq_sup_hammingWeight]
  exact Finset.sup_le fun y _ ↦ hammingWeight_le y

/-- A Boolean function $f$ has algebraic degree at most $r$ if and only if $M[f](y) = 0$ for every
vector $y$ with $\mathrm{wt}(y) > r$. -/
theorem algDegree_le_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} {r : ℕ} :
    algDegree f ≤ r ↔ ∀ y : Fin n → ZMod 2, r < hammingWeight y → moebiusTransform f y = 0 := by
  rw [algDegree, BooleanFunction.algebraicDegree_le_iff_anfCoeff]
  constructor
  · intro h y hy
    rw [moebiusTransform_eq_anfCoeff]
    exact h (vecSupport y) hy
  · intro h S hS
    have hy := h (vecSupportEquiv.symm S) (by simpa [hammingWeight_def] using hS)
    rwa [moebiusTransform_eq_anfCoeff, vecSupport_vecSupportEquiv_symm] at hy

lemma moebiusTransform_eq_zero_of_algDegree_lt {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {y : Fin n → ZMod 2} (h : algDegree f < hammingWeight y) :
    moebiusTransform f y = 0 :=
  algDegree_le_iff.mp le_rfl y h

lemma algDegree_add_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    algDegree (f + g) ≤ max (algDegree f) (algDegree g) :=
  BooleanFunction.algebraicDegree_add_le f g

/-- Two $n$-ary Boolean functions $f$ and $g$ of algebraic degree at most $r$ that agree on the
Hamming ball $B_r$ are equal on all of $\mathbb{F}_2^n$. -/
theorem eq_of_max_algDegree_le_of_eqOn_hammingBall {n r : ℕ}
    {f g : (Fin n → ZMod 2) → ZMod 2}
    (hdeg : max (algDegree f) (algDegree g) ≤ r)
    (heq : ∀ x ∈ hammingBall n r, f x = g x) :
    f = g := by
  have hdeg_f : algDegree f ≤ r := (le_max_left _ _).trans hdeg
  have hdeg_g : algDegree g ≤ r := (le_max_right _ _).trans hdeg
  suffices h : ∀ w : ℕ, ∀ y : Fin n → ZMod 2, hammingWeight y = w → f y = g y by
    ext y
    exact h (hammingWeight y) y rfl
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro y hyw
    by_cases hwr : w ≤ r
    · exact heq y (mem_hammingBall_iff.mpr (hyw.trans_le hwr))
    · have hrw : r < hammingWeight y := by omega
      have hmf : moebiusTransform f y = 0 := algDegree_le_iff.mp hdeg_f y hrw
      have hmg : moebiusTransform g y = 0 := algDegree_le_iff.mp hdeg_g y hrw
      rw [moebiusTransform_def, ← Finset.add_sum_erase _ _ (self_mem_subcubeFace y)] at hmf hmg
      have hfy : f y = ∑ x ∈ (subcubeFace y).erase y, f x := zmod2_eq_of_add_eq_zero hmf
      have hgy : g y = ∑ x ∈ (subcubeFace y).erase y, g x := zmod2_eq_of_add_eq_zero hmg
      rw [hfy, hgy]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases Finset.mem_erase.mp hx with ⟨hne, hxy⟩
      have hlt : hammingWeight x < w := by
        rw [← hyw]
        exact hammingWeight_lt_of_mem_subcubeFace_of_ne hxy hne
      exact ih (hammingWeight x) hlt x rfl

/-- Restriction of a degree-$\le d$ Boolean function to the Hamming ball $B_d$. -/
def restrictHammingBall (n d : ℕ)
    (f : {f : (Fin n → ZMod 2) → ZMod 2 // algDegree f ≤ d}) :
    hammingBall n d → ZMod 2 :=
  fun x ↦ f.1 x.1

lemma restrictHammingBall_def (n d : ℕ)
    (f : {f : (Fin n → ZMod 2) → ZMod 2 // algDegree f ≤ d}) (x : hammingBall n d) :
    restrictHammingBall n d f x = f.1 x.1 := rfl

@[simp, grind =]
lemma restrictHammingBall_apply (n d : ℕ)
    (f : {f : (Fin n → ZMod 2) → ZMod 2 // algDegree f ≤ d}) (x : hammingBall n d) :
    restrictHammingBall n d f x = f.1 x.1 := rfl

/-- Restriction to the Hamming ball $B_d$ is injective on Boolean functions of algebraic degree at
most $d$. -/
lemma restrictHammingBall_injective (n d : ℕ) :
    Function.Injective (restrictHammingBall n d) := by
  intro f g hfg
  ext x
  have heq : f.1 = g.1 :=
    eq_of_max_algDegree_le_of_eqOn_hammingBall (max_le f.2 g.2) fun y hy ↦
      congr_fun hfg ⟨y, hy⟩
  exact congr_fun heq x

/-- Equivalence between degree-$\le d$ Boolean functions and their Möbius coefficients supported on
the Hamming ball $B_d$. -/
def algDegreeLeMoebiusEquiv (n d : ℕ) :
    {f : (Fin n → ZMod 2) → ZMod 2 // algDegree f ≤ d} ≃ (hammingBall n d → ZMod 2) where
  toFun f x := moebiusTransform f.1 x.1
  invFun c :=
    ⟨moebiusTransform (fun y ↦ if hy : y ∈ hammingBall n d then c ⟨y, hy⟩ else 0), by
      rw [algDegree_le_iff]
      intro y hy
      rw [moebiusTransform_moebiusTransform]
      have hnot : y ∉ hammingBall n d := by
        rw [mem_hammingBall_iff]
        omega
      simp [hnot]⟩
  left_inv f := by
    ext x
    have hcoeff :
        (fun y ↦ if hy : y ∈ hammingBall n d then moebiusTransform f.1 y else 0) =
          moebiusTransform f.1 := by
      ext y
      split_ifs with hy
      · rfl
      · rw [mem_hammingBall_iff, not_le] at hy
        exact (algDegree_le_iff.mp f.2 y hy).symm
    change moebiusTransform
      (fun y ↦ if hy : y ∈ hammingBall n d then moebiusTransform f.1 y else 0) x = f.1 x
    rw [hcoeff, moebiusTransform_moebiusTransform]
  right_inv c := by
    ext ⟨x, hx⟩
    change moebiusTransform
      (moebiusTransform (fun y ↦ if hy : y ∈ hammingBall n d then c ⟨y, hy⟩ else 0)) x = c ⟨x, hx⟩
    rw [moebiusTransform_moebiusTransform]
    simp [hx]

/-- Restriction to the Hamming ball $B_d$ is a bijection from Boolean functions of algebraic degree
at most $d$ onto $B_d \to \mathbb{Z}/2\mathbb{Z}$. -/
theorem restrictHammingBall_bijective (n d : ℕ) :
    Function.Bijective (restrictHammingBall n d) :=
  (Fintype.bijective_iff_injective_and_card (restrictHammingBall n d)).mpr
    ⟨restrictHammingBall_injective n d, Fintype.card_congr (algDegreeLeMoebiusEquiv n d)⟩

/-- Equivalence between $n$-ary Boolean functions of algebraic degree at most $d$ and functions on
the Hamming ball $B_d$ given by evaluation restriction. -/
noncomputable def restrictHammingBallEquiv (n d : ℕ) :
    {f : (Fin n → ZMod 2) → ZMod 2 // algDegree f ≤ d} ≃ (hammingBall n d → ZMod 2) :=
  Equiv.ofBijective (restrictHammingBall n d) (restrictHammingBall_bijective n d)

@[simp, grind =]
lemma restrictHammingBallEquiv_apply (n d : ℕ)
    (f : {f : (Fin n → ZMod 2) → ZMod 2 // algDegree f ≤ d}) (x : hammingBall n d) :
    restrictHammingBallEquiv n d f x = f.1 x.1 := rfl

/-- The number of $n$-ary Boolean functions of algebraic degree at most $d$ is
$2^{\sum_{i=0}^d \binom{n}{i}}$. -/
theorem card_algDegree_le (n d : ℕ) :
    (Finset.univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 ↦ algDegree f ≤ d).card =
      2 ^ (∑ i ∈ Finset.range (d + 1), n.choose i) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (algDegreeLeMoebiusEquiv n d),
    Fintype.card_fun, ZMod.card, Fintype.card_coe, card_hammingBall]

end HammingAndDegree

/-! ### Coordinate Face $\Gamma_{n-2}$, Restriction Degree, and Asymptotic Bounds -/

section CoordinateFaceAndAsymptotics

/-- Embedding of the $(n-2)$-dimensional coordinate face
$\Gamma_{n-2} \hookrightarrow \mathbb{F}_2^n$ by padding the trailing two coordinates with $0$. -/
def embedFace (n : ℕ) (x : Fin (n - 2) → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if h : i.val < n - 2 then x ⟨i.val, h⟩ else 0

lemma embedFace_def (n : ℕ) (x : Fin (n - 2) → ZMod 2) (i : Fin n) :
    embedFace n x i = if h : i.val < n - 2 then x ⟨i.val, h⟩ else 0 := rfl

@[simp, grind =]
lemma embedFace_apply (n : ℕ) (x : Fin (n - 2) → ZMod 2) (i : Fin n) :
    embedFace n x i = if h : i.val < n - 2 then x ⟨i.val, h⟩ else 0 := rfl

lemma embedFace_injective (n : ℕ) : Function.Injective (embedFace n) := by
  intro x y hxy
  ext ⟨i, hi⟩
  have hi' : i < n := by omega
  have h := congr_fun hxy ⟨i, hi'⟩
  simpa [hi] using h

/-- Coordinate face embedding `embedFace n` preserves Hamming weight. -/
@[simp, grind =]
lemma hammingWeight_embedFace {n : ℕ} (x : Fin (n - 2) → ZMod 2) :
    hammingWeight (embedFace n x) = hammingWeight x := by
  unfold hammingWeight
  refine Finset.card_bij (fun i hi ↦ (⟨i.val, by
      have hne : embedFace n x i ≠ 0 := mem_vecSupport_iff.mp hi
      by_contra hge
      simp [hge] at hne⟩ : Fin (n - 2))) ?_ ?_ ?_
  · intro i hi
    have hne : embedFace n x i ≠ 0 := mem_vecSupport_iff.mp hi
    have hlt : i.val < n - 2 := by
      by_contra hge
      simp [hge] at hne
    rw [mem_vecSupport_iff]
    simpa [hlt] using hne
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj_iff.mp h)
  · intro j hj
    refine ⟨⟨j.val, by omega⟩, ?_, rfl⟩
    rw [mem_vecSupport_iff] at hj ⊢
    simpa [j.isLt] using hj

/-- The Möbius transform of the restriction of $g$ to the coordinate face `embedFace n` equals the
restriction of the Möbius transform of $g$. -/
theorem moebiusTransform_comp_embedFace {n : ℕ}
    (g : (Fin n → ZMod 2) → ZMod 2) (y : Fin (n - 2) → ZMod 2) :
    moebiusTransform (fun x ↦ g (embedFace n x)) y =
      moebiusTransform g (embedFace n y) := by
  rw [moebiusTransform_def, moebiusTransform_def]
  refine Finset.sum_bij (fun x _ ↦ embedFace n x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    rw [mem_subcubeFace_iff] at hx ⊢
    intro i hi
    have hlt : i.val < n - 2 := by
      by_contra hge
      simp [hge] at hi
    have hx' : x ⟨i.val, hlt⟩ ≠ 0 := by simpa [hlt] using hi
    have hy' : y ⟨i.val, hlt⟩ ≠ 0 := hx ⟨i.val, hlt⟩ hx'
    simpa [hlt] using hy'
  · intro x₁ _ x₂ _ h
    exact embedFace_injective n h
  · intro z hz
    rw [mem_subcubeFace_iff] at hz
    refine ⟨fun j ↦ z ⟨j.val, by omega⟩, ?_, ?_⟩
    · rw [mem_subcubeFace_iff]
      intro j hj
      have hz' := hz ⟨j.val, by omega⟩ hj
      simpa [j.isLt] using hz'
    · ext i
      by_cases hlt : i.val < n - 2
      · simp [hlt]
      · have hy0 : embedFace n y i = 0 := by simp [hlt]
        have hz0 : z i = 0 := by
          by_contra hzne
          exact hz i hzne hy0
        simp [hlt, hz0]

/-- Restricting a Boolean function $g : \mathbb{F}_2^n \to \mathbb{F}_2$ to the $(n-2)$-dimensional
face $\Gamma_{n-2}$ does not increase its algebraic degree. -/
theorem algDegree_comp_embedFace_le {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2) :
    algDegree (fun x : Fin (n - 2) → ZMod 2 ↦ g (embedFace n x)) ≤ algDegree g := by
  rw [algDegree_le_iff]
  intro y hy
  rw [moebiusTransform_comp_embedFace]
  exact moebiusTransform_eq_zero_of_algDegree_lt (by simpa [hammingWeight_embedFace] using hy)

/-- The recovery Hamming ball cardinality $Q_n = \sum_{i=0}^{n/2} \binom{n-2}{i}$ on the
$(n-2)$-dimensional face $\Gamma$. -/
def recoveryBallCard (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n / 2 + 1), (n - 2).choose i

lemma recoveryBallCard_def (n : ℕ) :
    recoveryBallCard n = ∑ i ∈ Finset.range (n / 2 + 1), (n - 2).choose i := rfl

lemma recoveryBallCard_eq_card_hammingBall (n : ℕ) :
    recoveryBallCard n = (hammingBall (n - 2) (n / 2)).card :=
  (card_hammingBall (n - 2) (n / 2)).symm

/-- The upper bound $T_n = 2^{\sum_{i=0}^{n/2} \binom{n-2}{i}}$ on the number of distinct
restrictions $g' = g|_\Gamma$ of degree-$\le n/2$ Boolean functions to an $(n-2)$-dimensional
face $\Gamma$. -/
def dualRestrictionBound (n : ℕ) : ℕ :=
  2 ^ recoveryBallCard n

lemma dualRestrictionBound_def (n : ℕ) :
    dualRestrictionBound n = 2 ^ recoveryBallCard n := rfl

lemma dualRestrictionBound_eq_card_algDegree_le (n : ℕ) :
    dualRestrictionBound n =
      (Finset.univ.filter fun g' : (Fin (n - 2) → ZMod 2) → ZMod 2 ↦
        algDegree g' ≤ n / 2).card :=
  (card_algDegree_le (n - 2) (n / 2)).symm

/-- For any finset $S$ of $n$-ary Boolean functions of algebraic degree at most $n/2$, the number of
distinct restrictions $g|_\Gamma$ to the $(n-2)$-dimensional coordinate face $\Gamma$ is at most
$T_n = 2^{\sum_{i=0}^{n/2} \binom{n-2}{i}}$. -/
theorem card_image_comp_embedFace_le_dualRestrictionBound {n : ℕ}
    (S : Finset ((Fin n → ZMod 2) → ZMod 2))
    (hdeg : ∀ g ∈ S, algDegree g ≤ n / 2) :
    (S.image fun g x ↦ g (embedFace n x)).card ≤ dualRestrictionBound n := by
  rw [dualRestrictionBound_eq_card_algDegree_le]
  refine Finset.card_le_card fun g' hg' ↦ ?_
  rcases Finset.mem_image.mp hg' with ⟨g, hgS, rfl⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, (algDegree_comp_embedFace_le g).trans (hdeg g hgS)⟩

/-! ### Binomial Symmetry Identities and Asymptotic Estimates for $Q_n$ and $T_n$ -/

/-- Symmetry identity for the half-sum of binomial coefficients in row $2k$:
$2 \sum_{i=0}^{k-1} \binom{2k}{i} + \binom{2k}{k} = 2^{2k}$. -/
lemma two_mul_sum_range_choose_add_centralBinom (k : ℕ) :
    2 * (∑ i ∈ Finset.range k, (2 * k).choose i) + (2 * k).choose k = 2 ^ (2 * k) := by
  have htot : (∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i) = 2 ^ (2 * k) :=
    Nat.sum_range_choose (2 * k)
  have hsplit : 2 * k + 1 = (k + 1) + k := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ] at htot
  have hrefl :
      (∑ i ∈ Finset.range k, (2 * k).choose (k + 1 + i)) =
        ∑ i ∈ Finset.range k, (2 * k).choose i := by
    rw [← Finset.sum_range_reflect (fun i ↦ (2 * k).choose (k + 1 + i)) k]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hidx : k + 1 + (k - 1 - i) = 2 * k - i := by omega
    rw [hidx, Nat.choose_symm (by omega)]
  linarith

/-- Half-row binomial sum identity for even $n = 2m$ ($m \ge 1$):
$\sum_{i=0}^{m} \binom{2m}{i} = 2^{2m-1} + \frac{1}{2}\binom{2m}{m}$. -/
theorem sum_range_choose_half_even {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range (m + 1), (2 * m).choose i) =
      2 ^ (2 * m - 1) + (2 * m).choose m / 2 := by
  have h2 :
      2 * (∑ i ∈ Finset.range (m + 1), (2 * m).choose i) =
        2 * 2 ^ (2 * m - 1) + (2 * m).choose m := by
    have hpow : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
    have h1 := two_mul_sum_range_choose_add_centralBinom m
    rw [Finset.sum_range_succ]
    linarith
  have hdiv := congr_arg (· / 2) h2
  rw [Nat.mul_div_right _ (by omega), add_comm (2 * 2 ^ (2 * m - 1)),
    Nat.add_mul_div_left _ _ (by omega), add_comm ((2 * m).choose m / 2)] at hdiv
  exact hdiv

/-- Exact decomposition of $Q_{2m} = \sum_{i=0}^{m} \binom{2m-2}{i}$ for $m \ge 2$:
$Q_{2m} = 2^{2m-3} + \frac{1}{2}\binom{2m-2}{m-1} + \binom{2m-2}{m}$. -/
theorem recoveryBallCard_two_mul {m : ℕ} (hm : 2 ≤ m) :
    recoveryBallCard (2 * m) =
      2 ^ (2 * m - 3) + (2 * m - 2).choose (m - 1) / 2 + (2 * m - 2).choose m := by
  rw [recoveryBallCard_def, Nat.mul_div_right m (by omega), Finset.sum_range_succ]
  have hhalf := sum_range_choose_half_even (m := m - 1) (by omega)
  rw [show 2 * (m - 1) = 2 * m - 2 by omega,
    show 2 * m - 2 - 1 = 2 * m - 3 by omega,
    show m - 1 + 1 = m by omega] at hhalf
  rw [hhalf]

/-- Lower bound $Q_{2m} \ge 2^{2m-3}$ for $m \ge 2$. -/
lemma two_pow_le_recoveryBallCard_two_mul {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (2 * m - 3) ≤ recoveryBallCard (2 * m) := by
  rw [recoveryBallCard_two_mul hm]
  omega

private lemma choose_succ_le_centralBinom (k : ℕ) :
    (2 * k).choose (k + 1) ≤ (2 * k).choose k := by
  have h := Nat.choose_succ_right_eq (2 * k) k
  rw [show 2 * k - k = k by omega] at h
  have hle : (2 * k).choose (k + 1) * (k + 1) ≤ (2 * k).choose k * (k + 1) := by
    rw [h]
    exact Nat.mul_le_mul_left _ (Nat.le_succ k)
  exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)

private lemma succ_mul_centralBinom_succ (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 : (2 * k + 1 + 1) * (2 * k + 1).choose k = (2 * k + 1 + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h2 : (2 * k + 1) * (2 * k).choose k = (2 * k + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k) k
  have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    have h := Nat.choose_symm (n := 2 * k + 1) (k := k + 1) (by omega)
    rwa [show 2 * k + 1 - (k + 1) = k by omega] at h
  have h1' :
      (2 * (k + 1)).choose (k + 1) * (k + 1) =
        2 * (k + 1) * (2 * k + 1).choose (k + 1) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ← h1, hsymm]
  calc (k + 1) * (2 * (k + 1)).choose (k + 1)
      = (2 * (k + 1)).choose (k + 1) * (k + 1) := by ring
    _ = 2 * ((2 * k + 1).choose (k + 1) * (k + 1)) := by rw [h1']; ring
    _ = 2 * (2 * k + 1) * (2 * k).choose k := by rw [← h2]; ring

/-- Central binomial coefficient upper bound:
$(2k + 1) \binom{2k}{k}^2 \le (2^{2k})^2$ for every $k \in \mathbb{N}$. -/
theorem mul_centralBinom_sq_le_two_pow (k : ℕ) :
    (2 * k + 1) * ((2 * k).choose k) ^ 2 ≤ (2 ^ (2 * k)) ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec := succ_mul_centralBinom_succ k
    have hpoly : (2 * k + 3) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by
      nlinarith
    have hmul :
        (k + 1) ^ 2 * ((2 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) ≤
          (k + 1) ^ 2 * (2 ^ (2 * (k + 1))) ^ 2 := by
      calc (k + 1) ^ 2 * ((2 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2)
          = (2 * k + 3) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) ^ 2 := by ring
        _ = 4 * ((2 * k + 3) * (2 * k + 1)) * ((2 * k + 1) * ((2 * k).choose k) ^ 2) := by
              rw [hrec]; ring
        _ ≤ 4 * (4 * (k + 1) ^ 2) * (2 ^ (2 * k)) ^ 2 := by
              exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpoly) ih
        _ = (k + 1) ^ 2 * (2 ^ (2 * (k + 1))) ^ 2 := by
              rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
              ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma centralBinom_le_two_pow_div_sqrt (k : ℕ) :
    ((2 * k).choose k : ℝ) ≤ (2 : ℝ) ^ (2 * k) / Real.sqrt (2 * (k : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr hpos
  rw [le_div_iff₀ hsqrt_pos]
  have hsq :
      (((2 * k).choose k : ℝ) * Real.sqrt (2 * (k : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ (2 * k)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le, mul_comm]
    exact_mod_cast mul_centralBinom_sq_le_two_pow k
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Explicit real upper bound for $Q_{2m}$ ($m \ge 2$):
$Q_{2m} \le 2^{2m-3} \left(1 + \frac{3}{\sqrt{2m - 1}}\right)$. -/
theorem recoveryBallCard_two_mul_le_real {m : ℕ} (hm : 2 ≤ m) :
    (recoveryBallCard (2 * m) : ℝ) ≤
      (2 : ℝ) ^ (2 * m - 3) * (1 + 3 / Real.sqrt (2 * (m : ℝ) - 1)) := by
  have hrec := recoveryBallCard_two_mul hm
  have hchoose_le : (2 * m - 2).choose m ≤ (2 * m - 2).choose (m - 1) := by
    have h := choose_succ_le_centralBinom (m - 1)
    rwa [show 2 * (m - 1) = 2 * m - 2 by omega, show m - 1 + 1 = m by omega] at h
  have hdiv_le : ((2 * m - 2).choose (m - 1) / 2 : ℕ) + (2 * m - 2).choose m ≤
      ((2 * m - 2).choose (m - 1) / 2 : ℕ) + (2 * m - 2).choose (m - 1) :=
    Nat.add_le_add_left hchoose_le _
  have hcast_div : (((2 * m - 2).choose (m - 1) / 2 : ℕ) : ℝ) ≤
      ((2 * m - 2).choose (m - 1) : ℝ) / 2 :=
    Nat.cast_div_le
  have hcb := centralBinom_le_two_pow_div_sqrt (m - 1)
  rw [show 2 * (m - 1) = 2 * m - 2 by omega] at hcb
  have harg : 2 * ((m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  rw [harg] at hcb
  have hpow : (2 : ℝ) ^ (2 * m - 2) = 2 * (2 : ℝ) ^ (2 * m - 3) := by
    rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega, pow_succ']
  have hstep1 :
      (recoveryBallCard (2 * m) : ℝ) ≤
        (2 : ℝ) ^ (2 * m - 3) + (3 / 2 : ℝ) * ((2 * m - 2).choose (m - 1) : ℝ) := by
    rw [hrec, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have hch : ((2 * m - 2).choose m : ℝ) ≤ ((2 * m - 2).choose (m - 1) : ℝ) := by
      exact_mod_cast hchoose_le
    linarith
  calc (recoveryBallCard (2 * m) : ℝ)
      ≤ (2 : ℝ) ^ (2 * m - 3) + (3 / 2 : ℝ) * ((2 * m - 2).choose (m - 1) : ℝ) := hstep1
    _ ≤ (2 : ℝ) ^ (2 * m - 3) +
          (3 / 2 : ℝ) * ((2 : ℝ) ^ (2 * m - 2) / Real.sqrt (2 * (m : ℝ) - 1)) := by
          gcongr
    _ = (2 : ℝ) ^ (2 * m - 3) * (1 + 3 / Real.sqrt (2 * (m : ℝ) - 1)) := by
          rw [hpow]
          ring

/-- Asymptotic equivalence $Q_{2m} / 2^{2m-3} \to 1$ as $m \to \infty$, formalizing
$Q_n = 2^{n-3}(1 + o(1))$ for even $n = 2m$. -/
theorem tendsto_recoveryBallCard_div_two_pow :
    Filter.Tendsto
      (fun m : ℕ ↦ (recoveryBallCard (2 * m) : ℝ) / (2 : ℝ) ^ (2 * m - 3))
      Filter.atTop (nhds 1) := by
  have hsqrt_atTop :
      Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (2 * (m : ℝ) - 1)) Filter.atTop Filter.atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    refine Filter.Tendsto.atTop_add ?_ tendsto_const_nhds
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2))
  have hupper :
      Filter.Tendsto (fun m : ℕ ↦ 1 + 3 / Real.sqrt (2 * (m : ℝ) - 1))
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ by
      rw [one_le_div₀ (by positivity)]
      exact_mod_cast two_pow_le_recoveryBallCard_two_mul hm⟩
  · exact Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ by
      rw [div_le_iff₀ (by positivity)]
      simpa [mul_comm] using recoveryBallCard_two_mul_le_real hm⟩

/-- Base comparison inequality from Section 3:
$6^{3 \cdot 2^{n-6}} 2^{2^{n-2}} < 2^{3 \cdot 2^{n-3}}$ for all $n \ge 6$. -/
theorem six_pow_three_mul_two_pow_lt {n : ℕ} (hn : 6 ≤ n) :
    6 ^ (3 * 2 ^ (n - 6)) * 2 ^ (2 ^ (n - 2)) < 2 ^ (3 * 2 ^ (n - 3)) := by
  set k : ℕ := 2 ^ (n - 6)
  have hk_pos : 0 < k := by positivity
  have h_n2 : 2 ^ (n - 2) = 16 * k := by
    dsimp [k]
    rw [show n - 2 = 4 + (n - 6) by omega, pow_add]
    norm_num
  have h_n3 : 3 * 2 ^ (n - 3) = 24 * k := by
    dsimp [k]
    rw [show n - 3 = 3 + (n - 6) by omega, pow_add]
    ring
  rw [h_n2, h_n3, pow_mul, pow_mul, ← mul_pow, pow_mul]
  exact Nat.pow_lt_pow_left (by decide : 6 ^ 3 * 2 ^ 16 < 2 ^ 24) hk_pos.ne'

/-- Logarithmic exponent comparison $\frac{1}{4} + \frac{3}{8}\log_2 6 < \frac{3}{8}$, expressed as
$(2 + 3 \log_2 6) / 8 < 3$. -/
theorem two_add_three_mul_logb_two_six_div_eight_lt_three :
    (2 + 3 * Real.logb 2 6) / 8 < 3 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6_lt : Real.log 6 < 3 * Real.log 2 := by
    have hpow : (3 : ℝ) * Real.log 2 = Real.log (2 ^ 3 : ℝ) := by
      rw [Real.log_pow]
      ring
    rw [hpow]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have hlogb : Real.logb 2 6 < 3 := by
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    exact hlog6_lt
  linarith

end CoordinateFaceAndAsymptotics

end Papers.arxiv_2107_14583
