module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Aten, Alex Iosevich, "A
   multi-linear geometric estimate", arXiv:2112.00810, https://arxiv.org/abs/2112.00810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00810.Defs

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Convex.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# Pure-Tensor Nonvanishing, Factor Scaling Identifiability, and Counting Lower Bound

This module establishes pure-tensor vanishing and scaling-identifiability criteria over fields
together with the lower bound $|E^{\boxtimes(n-1)}| \ge |E|^{n-1} / q^{n-2}$ used in the proof of
Theorem 1 (`main.tex:295`) of Charlotte Aten and Alex Iosevich,
*A multi-linear geometric estimate* (`arXiv:2112.00810v1`).

## Main declarations

* `Papers.arxiv_2112_00810.tprod_ne_zero` and `tprod_eq_zero_iff`: a pure tensor
  `PiTensorProduct.tprod F x` over a field `F` vanishes if and only if some factor `x i` is zero.
* `Papers.arxiv_2112_00810.tprod_eq_tprod_iff_of_ne_zero`: equality of pure tensors of nonzero
  vectors over a field holds if and only if the factors differ by coordinatewise units whose
  product is `1`.
* `Papers.arxiv_2112_00810.card_boxtimesFinset_of_zero_notMem`: counting lower bound
  $|E^{\boxtimes m}| \ge |E|^m / (q - 1)^{m - 1}$ when $0 \notin E$ and $m \ge 1$.
* `Papers.arxiv_2112_00810.convex_pow_two_point_ineq`: convexity inequality
  $(s + 1)^m / q^{m - 1} \le s^m / (q - 1)^{m - 1} + 1$ for $q \ge 2$, $m \ge 1$, and $s \ge 0$.
* `Papers.arxiv_2112_00810.card_boxtimesFinset_ge`: the unconditional lower bound
  $|E^{\boxtimes(n-1)}| \ge |E|^{n-1} / q^{n-2}$ for $n \ge 2$.

## Source correspondence

* `main.tex` (`arXiv:2112.00810v1`):
  * Section 2 (`main.tex:295`): `card_boxtimesFinset_ge` (proved via
    `tprod_eq_tprod_iff_of_ne_zero`, `card_boxtimesFinset_of_zero_notMem`, and
    `convex_pow_two_point_ineq`).
-/

namespace Papers.arxiv_2112_00810

open scoped TensorProduct

public section

/-! ### 1. Pure-tensor nonvanishing and equality up to unit scaling -/

/-- Over a field `F`, a pure tensor `PiTensorProduct.tprod F x` of nonzero vectors
`x : Fin m → V` is nonzero. -/
theorem tprod_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m : ℕ} {x : Fin m → V} (hx : ∀ i, x i ≠ 0) :
    PiTensorProduct.tprod F x ≠ 0 := by
  classical
  choose f hf using fun i ↦ Module.Projective.exists_dual_eq_one F (hx i)
  intro h0
  have heval := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[F] i, f i)) h0
  rw [PiTensorProduct.dualDistrib_apply, map_zero] at heval
  simp [hf] at heval

/-- Over a field `F`, a pure tensor `PiTensorProduct.tprod F x` vanishes if and only if at least
one factor `x i` equals zero. -/
theorem tprod_eq_zero_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m : ℕ} (x : Fin m → V) :
    PiTensorProduct.tprod F x = 0 ↔ ∃ i, x i = 0 := by
  constructor
  · intro h0
    by_contra! hx
    exact tprod_ne_zero hx h0
  · rintro ⟨i, hi⟩
    exact (PiTensorProduct.tprod F).map_coord_zero i hi

/-- Over a field `F`, two pure tensors of nonzero vectors `x, y : Fin m → V` are equal if and
only if there exists a tuple of units `c : Fin m → Fˣ` with `∏ i, c i = 1` such that
`y i = (c i : F) • x i` for all `i`. -/
theorem tprod_eq_tprod_iff_of_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m : ℕ} {x y : Fin m → V} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    PiTensorProduct.tprod F x = PiTensorProduct.tprod F y ↔
      ∃ c : Fin m → Fˣ, (∏ i, c i) = 1 ∧ ∀ i, y i = (c i : F) • x i := by
  classical
  constructor
  · intro heq
    have hmem : ∀ i : Fin m, y i ∈ F ∙ x i := by
      intro i
      by_contra hy_not
      let W : Submodule F V := F ∙ x i
      have hq_ne : W.mkQ (y i) ≠ 0 := by
        simpa [Submodule.Quotient.mk_eq_zero W] using hy_not
      obtain ⟨g₀, hg₀⟩ := Module.Projective.exists_dual_eq_one F hq_ne
      let g : Module.Dual F V := g₀.comp W.mkQ
      have hgx : g (x i) = 0 := by
        have hxW : x i ∈ W := Submodule.mem_span_singleton_self (x i)
        simp [g, (Submodule.Quotient.mk_eq_zero W).mpr hxW]
      have hgy : g (y i) = 1 := hg₀
      choose f hf using fun j ↦ Module.Projective.exists_dual_eq_one F (hy j)
      have heval :=
        congrArg (PiTensorProduct.dualDistrib (⨂ₜ[F] j, Function.update f i g j)) heq
      simp only [PiTensorProduct.dualDistrib_apply] at heval
      have hlhs : (∏ j : Fin m, Function.update f i g j (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hgx])
      have hrhs : (∏ j : Fin m, Function.update f i g j (y j)) = 1 := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj
          simp [hgy]
        · simp [hj, hf j]
      rw [hlhs, hrhs] at heval
      exact zero_ne_one heval
    have ha_ex : ∀ i : Fin m, ∃ a : F, a • x i = y i :=
      fun i ↦ Submodule.mem_span_singleton.mp (hmem i)
    choose a ha using ha_ex
    have ha_ne : ∀ i : Fin m, a i ≠ 0 := by
      intro i hai
      apply hy i
      rw [← ha i, hai, zero_smul]
    let c : Fin m → Fˣ := fun i ↦ Units.mk0 (a i) (ha_ne i)
    refine ⟨c, ?_, fun i ↦ ?_⟩
    · have hsmul : PiTensorProduct.tprod F y =
          (∏ i : Fin m, (c i : F)) • PiTensorProduct.tprod F x := by
        have hy_fun : y = fun i ↦ (c i : F) • x i := funext fun i ↦ (ha i).symm
        rw [hy_fun, (PiTensorProduct.tprod F).map_smul_univ (fun i ↦ (c i : F)) x]
        simp only [RingHom.id_apply]
      have hsub : ((∏ i : Fin m, (c i : F)) - 1) • PiTensorProduct.tprod F x = 0 := by
        rw [sub_smul, one_smul, ← hsmul, heq, sub_self]
      have hprod1 : (∏ i : Fin m, (c i : F)) = 1 :=
        sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (tprod_ne_zero hx))
      ext
      simpa using hprod1
    · exact (ha i).symm
  · rintro ⟨c, hc, hxy⟩
    have hy_fun : y = fun i ↦ (c i : F) • x i := funext hxy
    have hprod1 : (∏ i : Fin m, (c i : F)) = 1 := by
      simpa using congrArg Units.val hc
    rw [hy_fun, (PiTensorProduct.tprod F).map_smul_univ (fun i ↦ (c i : F)) x]
    simp only [RingHom.id_apply, hprod1, one_smul]

/-! ### 2. Pure-tensor cardinality lower bound -/

private lemma card_fin_units_prod_eq_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) :
    (Finset.univ.filter fun c : Fin (k + 1) → Fˣ ↦ (∏ i, c i) = 1).card =
      (Fintype.card F - 1) ^ k := by
  let e : { c : Fin (k + 1) → Fˣ // (∏ i, c i) = 1 } ≃ (Fin k → Fˣ) :=
    { toFun := fun c i ↦ c.1 i.succ
      invFun := fun d ↦
        ⟨Fin.cons (∏ i, d i)⁻¹ d, by
          rw [Fin.prod_univ_succ]
          simp⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero]
          have hc' : c 0 * ∏ j : Fin k, c j.succ = 1 := by
            simpa [Fin.prod_univ_succ] using hc
          exact congrArg Units.val (eq_inv_of_mul_eq_one_left hc').symm
        · simp
      right_inv := fun d ↦ by
        ext i
        simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_units]

/-- If `0 ∉ E` and `1 ≤ m`, then $|E^{\boxtimes m}| \ge |E|^m / (q - 1)^{m - 1}$. -/
theorem card_boxtimesFinset_of_zero_notMem {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] {m : ℕ} (hm : 1 ≤ m) {E : Finset V} (h0 : (0 : V) ∉ E) :
    (E.card : ℝ) ^ m / ((Fintype.card F : ℝ) - 1) ^ (m - 1) ≤
      ((boxtimesFinset F E m).card : ℝ) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let S : Finset (Fin (k + 1) → V) := Fintype.piFinset fun _ : Fin (k + 1) ↦ E
  let U : Finset (Fin (k + 1) → Fˣ) :=
    Finset.univ.filter fun c : Fin (k + 1) → Fˣ ↦ (∏ i, c i) = 1
  have hmaps : ∀ x ∈ S, PiTensorProduct.tprod F x ∈ boxtimesFinset F E (k + 1) := by
    intro x hx
    exact tprod_mem_boxtimesFinset (Fintype.mem_piFinset.mp hx)
  have hfiber : ∀ b ∈ boxtimesFinset F E (k + 1),
      (S.filter fun y ↦ PiTensorProduct.tprod F y = b).card ≤ (Fintype.card F - 1) ^ k := by
    intro b hb
    obtain ⟨x₀, hx₀E, rfl⟩ := mem_boxtimesFinset_iff.mp hb
    have hx₀_ne : ∀ i, x₀ i ≠ 0 := fun i hi ↦ h0 (hi ▸ hx₀E i)
    let g : (Fin (k + 1) → Fˣ) → (Fin (k + 1) → V) := fun c i ↦ (c i : F) • x₀ i
    have hsub : (S.filter fun y ↦ PiTensorProduct.tprod F y = PiTensorProduct.tprod F x₀) ⊆
        U.image g := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hyE : ∀ i, y i ∈ E := Fintype.mem_piFinset.mp hy.1
      have hy_ne : ∀ i, y i ≠ 0 := fun i hi ↦ h0 (hi ▸ hyE i)
      obtain ⟨c, hcprod, hcy⟩ :=
        (tprod_eq_tprod_iff_of_ne_zero hx₀_ne hy_ne).mp hy.2.symm
      rw [Finset.mem_image]
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcprod⟩, funext fun i ↦ (hcy i).symm⟩
    calc
      (S.filter fun y ↦ PiTensorProduct.tprod F y = PiTensorProduct.tprod F x₀).card
          ≤ (U.image g).card := Finset.card_le_card hsub
      _ ≤ U.card := Finset.card_image_le
      _ = (Fintype.card F - 1) ^ k := card_fin_units_prod_eq_one F k
  have hnat : S.card ≤ (Fintype.card F - 1) ^ k * (boxtimesFinset F E (k + 1)).card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps ((Fintype.card F - 1) ^ k) hfiber
  have hScard : S.card = E.card ^ (k + 1) := by
    simp [S, Fintype.card_piFinset]
  rw [hScard] at hnat
  have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt Fintype.one_lt_card
  have hreal : (E.card : ℝ) ^ (k + 1) ≤
      ((Fintype.card F : ℝ) - 1) ^ k * ((boxtimesFinset F E (k + 1)).card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one] at this
  have hden_pos : 0 < ((Fintype.card F : ℝ) - 1) ^ k := by
    have hqgt1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    exact pow_pos (sub_pos.mpr hqgt1) k
  exact (div_le_iff₀' hden_pos).mpr hreal

/-- Convexity inequality used to induct from `E \ {0}` to `E`: for `2 ≤ q`, `1 ≤ m`, and `0 ≤ s`,
$(s + 1)^m / q^{m - 1} \le s^m / (q - 1)^{m - 1} + 1$. -/
theorem convex_pow_two_point_ineq {q s : ℝ} (hq : 2 ≤ q) {m : ℕ} (hm : 1 ≤ m) (hs : 0 ≤ s) :
    (s + 1) ^ m / q ^ (m - 1) ≤ s ^ m / (q - 1) ^ (m - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have ha : 0 ≤ (q - 1) / q := div_nonneg hq1_pos.le hq_pos.le
  have hb : 0 ≤ 1 / q := div_nonneg zero_le_one hq_pos.le
  have hab : (q - 1) / q + 1 / q = 1 := by
    field_simp
    ring
  have hx : s / (q - 1) ∈ Set.Ici (0 : ℝ) := div_nonneg hs hq1_pos.le
  have hy : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := zero_le_one
  have hconv := (convexOn_pow (𝕜 := ℝ) (k + 1)).2 hx hy ha hb hab
  simp only [smul_eq_mul, one_pow, mul_one] at hconv
  have hmid : (q - 1) / q * (s / (q - 1)) + 1 / q = (s + 1) / q := by
    field_simp
  rw [hmid, div_pow, div_pow, pow_succ q k, pow_succ (q - 1) k] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hq_pos.le
  have hlhs : q * ((s + 1) ^ (k + 1) / (q ^ k * q)) = (s + 1) ^ (k + 1) / q ^ k := by
    have hqk : q ^ k ≠ 0 := pow_ne_zero k hq_pos.ne'
    field_simp
  have hrhs : q * ((q - 1) / q * (s ^ (k + 1) / ((q - 1) ^ k * (q - 1))) + 1 / q) =
      s ^ (k + 1) / (q - 1) ^ k + 1 := by
    have hq1k : (q - 1) ^ k ≠ 0 := pow_ne_zero k hq1_pos.ne'
    field_simp
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- For any finite subset $E \subset V$ over a finite field $F$ of size $q$ and any $n \ge 2$,
$|E^{\boxtimes(n-1)}| \ge |E|^{n-1} / q^{n-2}$. -/
theorem card_boxtimesFinset_ge {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 2 ≤ n) (E : Finset V) :
    ((boxtimesFinset F E (n - 1)).card : ℝ) ≥
      (E.card : ℝ) ^ (n - 1) / (Fintype.card F : ℝ) ^ (n - 2) := by
  classical
  have hm : 1 ≤ n - 1 := by omega
  have hnm : n - 2 = (n - 1) - 1 := by omega
  rw [hnm]
  have hq2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq1_pos : 0 < (Fintype.card F : ℝ) - 1 := by linarith
  by_cases h0 : (0 : V) ∈ E
  · let E₀ : Finset V := E.erase (0 : V)
    have h0_not : (0 : V) ∉ E₀ := Finset.notMem_erase 0 E
    have hEcard : (E.card : ℝ) = (E₀.card : ℝ) + 1 := by
      have hnat : E₀.card + 1 = E.card := Finset.card_erase_add_one h0
      exact_mod_cast hnat.symm
    have h0_mem : (0 : ⨂[F]^(n - 1) V) ∈ boxtimesFinset F E (n - 1) := by
      have hzero_eq : PiTensorProduct.tprod F (fun _ : Fin (n - 1) ↦ (0 : V)) = 0 :=
        (PiTensorProduct.tprod F).map_coord_zero ⟨0, hm⟩ rfl
      rw [← hzero_eq]
      exact tprod_mem_boxtimesFinset fun _ ↦ h0
    have h0_notMem : (0 : ⨂[F]^(n - 1) V) ∉ boxtimesFinset F E₀ (n - 1) := by
      intro hmem
      obtain ⟨x, hxE₀, hx0⟩ := mem_boxtimesFinset_iff.mp hmem
      have hx_ne : ∀ i, x i ≠ 0 := fun i hi ↦ h0_not (hi ▸ hxE₀ i)
      exact tprod_ne_zero hx_ne hx0
    have hsub : boxtimesFinset F E₀ (n - 1) ⊆ boxtimesFinset F E (n - 1) := by
      intro t ht
      obtain ⟨x, hxE₀, rfl⟩ := mem_boxtimesFinset_iff.mp ht
      exact tprod_mem_boxtimesFinset fun i ↦ Finset.erase_subset 0 E (hxE₀ i)
    have hcard_box :
        ((boxtimesFinset F E₀ (n - 1)).card : ℝ) + 1 ≤
          ((boxtimesFinset F E (n - 1)).card : ℝ) := by
      have hnat : (boxtimesFinset F E₀ (n - 1)).card + 1 ≤ (boxtimesFinset F E (n - 1)).card := by
        rw [← Finset.card_insert_of_notMem h0_notMem]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0_mem, hsub⟩)
      exact_mod_cast hnat
    have hbase := card_boxtimesFinset_of_zero_notMem (F := F) hm h0_not
    have hconv :=
      convex_pow_two_point_ineq hq2 hm (Nat.cast_nonneg E₀.card : (0 : ℝ) ≤ E₀.card)
    rw [hEcard]
    linarith
  · have hbase := card_boxtimesFinset_of_zero_notMem (F := F) hm h0
    have hden_le : ((Fintype.card F : ℝ) - 1) ^ ((n - 1) - 1) ≤
        (Fintype.card F : ℝ) ^ ((n - 1) - 1) :=
      pow_le_pow_left₀ hq1_pos.le (by linarith) ((n - 1) - 1)
    have hden_pos : 0 < ((Fintype.card F : ℝ) - 1) ^ ((n - 1) - 1) :=
      pow_pos hq1_pos ((n - 1) - 1)
    have hdiv_le : (E.card : ℝ) ^ (n - 1) / (Fintype.card F : ℝ) ^ ((n - 1) - 1) ≤
        (E.card : ℝ) ^ (n - 1) / ((Fintype.card F : ℝ) - 1) ^ ((n - 1) - 1) :=
      div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) _) hden_pos hden_le
    exact hdiv_le.trans hbase

end

end Papers.arxiv_2112_00810
