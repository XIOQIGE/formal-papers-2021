module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Yan, Junling Zhou, "Infinite
   Families of Linear Codes Supporting More t-Designs", arXiv:2106.10903,
   https://arxiv.org/abs/2106.10903, DOI: https://doi.org/10.1109/tit.2022.3156072. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10903.PglAlltop

/-!
# Alltop's Short-Orbit Family, Stabilizer Order $4$, and Block Count $\binom{q+1}{4}$

This module formalizes Alltop's short-orbit block family on $\mathbb{P}_F(F^2)$ over finite fields
$F = \mathrm{GF}(2^m)$ with $m$ odd, proving the Keranen–Kreher stabilizer and cardinality theorems
used in Lemma 5.12 of Qianqian Yan and Junling Zhou (`arXiv:2106.10903`):
1. `alltopBlocks`: the finite set of $5$-subsets of $\mathbb{P}_F(F^2)$ stabilized by some
   non-identity element of $\mathrm{PGL}(2, F)$, with membership lemma `mem_alltopBlocks`.
2. `alltopBlocks_fixing_projInfty_iff`: blocks stabilized by a non-identity element fixing
   $\infty$ are precisely the sets
   $\{\text{projChart } a_1, \text{projChart } (a_1 + c), \text{projChart } a_2,
   \text{projChart } (a_2 + c), \infty\}$.
3. `existsUnique_fixedPoint_of_mem_alltopBlocks`: every Alltop block has a unique point fixed by
   every non-identity element of its setwise stabilizer (proved via the $3 \nmid 2^m - 1$
   obstruction for $m$ odd).
4. `card_stabilizer_of_mem_alltopBlocks`: every Alltop block has setwise stabilizer in
   $\mathrm{PGL}(2, F)$ of order $4$.
5. `card_alltopBlocks`: the total number of Alltop blocks is $\binom{2^m + 1}{4}$.

## Main declarations

* `alltopBlocks`, `mem_alltopBlocks`
* `alltopBlocks_fixing_projInfty_iff`
* `existsUnique_fixedPoint_of_mem_alltopBlocks`
* `card_stabilizer_of_mem_alltopBlocks`
* `card_alltopBlocks`

## Source correspondence

* `main.tex`, Subsection 5.3, lines 952–982:
  - Alltop's short-orbit family (lines 952–956, 980): `alltopBlocks`, `mem_alltopBlocks`,
    `alltopBlocks_fixing_projInfty_iff`, `existsUnique_fixedPoint_of_mem_alltopBlocks`.
  - Keranen–Kreher stabilizer order $4$ and count $|\mathcal{A}| = \binom{q + 1}{4}$
    (lines 952, 980): `card_stabilizer_of_mem_alltopBlocks`, `card_alltopBlocks`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10903

open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise

section AlltopFamilyAndCount

private lemma alltopC_pos_of_card_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : 1 ≤ k := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  by_contra hk; obtain rfl : k = 0 := by omega
  simp at hK; omega

private lemma alltopC_charP_two_of_card_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : CharP K 2 := by
  let p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card K p
  have hdvd : p ∣ 2 ^ k := hK ▸ hn ▸ dvd_pow_self p n.ne_zero
  have hp2 : p = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp (Nat.Prime.dvd_of_dvd_pow hp hdvd)).resolve_left hp.ne_one
  exact hp2 ▸ inferInstance

private lemma alltopC_eq_projInfty_or_exists_projChart {K : Type*} [Field K]
    (p : ℙ K (Fin 2 → K)) :
    p = CircleGeometry.projInfty K ∨ ∃ x : K, p = CircleGeometry.projChart x := by
  induction p using Projectivization.ind with | h v hv =>
  by_cases hv1 : v 1 = 0
  · left; rw [CircleGeometry.projInfty_def]
    exact (Projectivization.mk_eq_mk_iff' K v ![1, 0] hv _).mpr
      ⟨v 0, funext <| Fin.forall_fin_two.mpr ⟨by simp, by simp [hv1]⟩⟩
  · right; refine ⟨v 0 / v 1, ?_⟩; rw [CircleGeometry.projChart_def]
    exact (Projectivization.mk_eq_mk_iff' K v ![v 0 / v 1, 1] hv _).mpr
      ⟨v 1, funext <| Fin.forall_fin_two.mpr ⟨by simp [mul_div_cancel₀ _ hv1], by simp⟩⟩

private lemma alltopC_not_three_dvd_two_pow_sub_one_of_odd {m : ℕ} (hm : Odd m) :
    ¬ 3 ∣ 2 ^ m - 1 := by
  obtain ⟨k, rfl⟩ := hm
  have hpow3 : ∀ n : ℕ, 2 ^ (2 * n + 1) % 3 = 2 := fun n ↦ by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]; decide
  have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
  rintro ⟨d, hd⟩
  have hmod : (2 ^ (2 * k + 1) - 1) % 3 = 0 := by rw [hd]; omega
  have hmod' : 2 ^ (2 * k + 1) % 3 = ((2 ^ (2 * k + 1) - 1) + 1) % 3 := by
    rw [Nat.sub_add_cancel hpos]
  rw [Nat.add_mod, hmod, hpow3 k] at hmod'; revert hmod'; decide

private lemma alltopC_quad_eq_zero_of_gl {K : Type*} [Field K] [CharP K 2] (M : GL (Fin 2) K) :
    M.1 ^ 2 + (M.1.trace • (1 : Matrix (Fin 2) (Fin 2) K)) * M.1 +
      (M.1.det • (1 : Matrix (Fin 2) (Fin 2) K)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Algebra.smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.det_fin_two, Matrix.trace_fin_two, sq,
      Fin.sum_univ_two, smul_eq_mul, Matrix.zero_apply, ite_true, mul_one, CharTwo.sub_eq_add]
  · calc M.1 0 0 * M.1 0 0 + M.1 0 1 * M.1 1 0 +
          (M.1 0 0 + M.1 1 1) * M.1 0 0 + (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0)
      _ = (M.1 0 0 * M.1 0 0 + M.1 0 0 * M.1 0 0) +
          (M.1 0 1 * M.1 1 0 + M.1 0 1 * M.1 1 0) +
          (M.1 1 1 * M.1 0 0 + M.1 0 0 * M.1 1 1) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero, mul_comm]
  · change M.1 0 0 * M.1 0 1 + M.1 0 1 * M.1 1 1 + (M.1 0 0 + M.1 1 1) * M.1 0 1 +
      (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * 0 = 0
    calc M.1 0 0 * M.1 0 1 + M.1 0 1 * M.1 1 1 + (M.1 0 0 + M.1 1 1) * M.1 0 1 +
          (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * 0
      _ = (M.1 0 0 * M.1 0 1 + M.1 0 0 * M.1 0 1) +
          (M.1 0 1 * M.1 1 1 + M.1 0 1 * M.1 1 1) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  · change M.1 1 0 * M.1 0 0 + M.1 1 1 * M.1 1 0 + (M.1 0 0 + M.1 1 1) * M.1 1 0 +
      (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * 0 = 0
    calc M.1 1 0 * M.1 0 0 + M.1 1 1 * M.1 1 0 + (M.1 0 0 + M.1 1 1) * M.1 1 0 +
          (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * 0
      _ = (M.1 1 0 * M.1 0 0 + M.1 1 0 * M.1 0 0) +
          (M.1 1 1 * M.1 1 0 + M.1 1 1 * M.1 1 0) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  · calc M.1 1 0 * M.1 0 1 + M.1 1 1 * M.1 1 1 +
          (M.1 0 0 + M.1 1 1) * M.1 1 1 + (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0)
      _ = (M.1 1 1 * M.1 1 1 + M.1 1 1 * M.1 1 1) +
          (M.1 0 0 * M.1 1 1 + M.1 0 0 * M.1 1 1) +
          (M.1 1 0 * M.1 0 1 + M.1 1 0 * M.1 0 1) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero, mul_comm]

/-- Alltop's short-orbit block family on $\mathbb{P}_F(F^2)$: the $5$-element subsets stabilized by
some non-identity element of $\mathrm{PGL}(2, F)$. -/
@[expose] noncomputable def alltopBlocks (F : Type*) [Field F] [Fintype F] :
    Finset (Finset (ℙ F (Fin 2 → F))) := by
  classical
  exact (Finset.univ.powersetCard 5).filter fun B ↦
    ∃ f : PGL(2, F), f ≠ 1 ∧ B.image (f • ·) = B

theorem mem_alltopBlocks {F : Type*} [Field F] [Fintype F] {B : Finset (ℙ F (Fin 2 → F))} :
    B ∈ alltopBlocks F ↔ B.card = 5 ∧ ∃ f : PGL(2, F), f ≠ 1 ∧
      (by classical exact B.image (f • ·)) = B := by
  classical
  simp [alltopBlocks, Finset.mem_filter, Finset.mem_powersetCard]

private noncomputable def alltop_transPGL {F : Type*} [Field F] (c : F) : PGL(2, F) :=
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![1, c], ![0, 1]])
    (by simp [Matrix.det_fin_two]))

private lemma alltop_transPGL_smul_projInfty {F : Type*} [Field F] (c : F) :
    alltop_transPGL c • CircleGeometry.projInfty F = CircleGeometry.projInfty F := by
  rw [alltop_transPGL, CircleGeometry.projInfty_def, Projectivization.PGL.mk_smul_mk,
    Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext <| Fin.forall_fin_two.mpr ⟨by simp [Units.smul_def], by simp [Units.smul_def]⟩⟩

private lemma alltop_transPGL_smul_projChart {F : Type*} [Field F] (c x : F) :
    alltop_transPGL c • CircleGeometry.projChart x = CircleGeometry.projChart (x + c) := by
  rw [alltop_transPGL, CircleGeometry.projChart_def, CircleGeometry.projChart_def,
    Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, funext <| Fin.forall_fin_two.mpr
    ⟨by simp [Units.smul_def], by simp [Units.smul_def]⟩⟩

private lemma alltop_transPGL_eq_one_iff {F : Type*} [Field F] {c : F} :
    alltop_transPGL c = 1 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h; rw [alltop_transPGL]; convert Matrix.ProjGenLinGroup.mk_one using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have h0 : alltop_transPGL c • CircleGeometry.projChart (0 : F) = CircleGeometry.projChart 0 := by
    rw [h, one_smul]
  rw [alltop_transPGL_smul_projChart, zero_add, CircleGeometry.projChart_inj] at h0
  exact h0

private lemma alltop_involution_fixing_projInfty_eq_trans {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) {f : PGL(2, F)} (hf1 : f ≠ 1) (hf2 : f ^ 2 = 1)
    (hInf : f • CircleGeometry.projInfty F = CircleGeometry.projInfty F) :
    ∃ c : F, c ≠ 0 ∧ f = alltop_transPGL c := by
  have _ : CharP F 2 := alltopC_charP_two_of_card_eq_two_pow hF
  obtain ⟨M, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective f
  rw [CircleGeometry.projInfty_def, Projectivization.PGL.mk_smul_mk,
    Projectivization.mk_eq_mk_iff] at hInf
  obtain ⟨s, hs⟩ := hInf
  have hM10 : M 1 0 = 0 := by
    simpa [Units.smul_def, Matrix.mulVec, dotProduct] using (congrFun hs 1).symm
  have hM11 : M 1 1 ≠ 0 := fun h0 ↦ M.det.ne_zero <| by
    change M.1.det = 0; rw [Matrix.det_fin_two, h0, hM10, mul_zero, mul_zero, sub_self]
  have htr : M.1.trace = 0 := by
    have hf2' := hf2
    rw [sq, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hf2'
    obtain ⟨c, hc⟩ := hf2'
    have h00 : c = M 0 0 ^ 2 := by
      have := congrFun (congrFun hc 0) 0
      simpa [Matrix.scalar, Matrix.mul_apply, Fin.sum_univ_two, hM10, sq] using this
    have h11 : c = M 1 1 ^ 2 := by
      have := congrFun (congrFun hc 1) 1
      simpa [Matrix.scalar, Matrix.mul_apply, Fin.sum_univ_two, hM10, sq] using this
    have heq : M 0 0 = M 1 1 := by
      have hsq : (M 0 0 + M 1 1) ^ 2 = 0 := by
        rw [add_sq', two_mul, CharTwo.add_self_eq_zero, zero_mul, add_zero, ← h00, ← h11,
          CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [Matrix.trace_fin_two, heq, CharTwo.add_self_eq_zero]
  have hM00_eq_11 : M 0 0 = M 1 1 := CharTwo.add_eq_zero.mp (by rwa [← Matrix.trace_fin_two])
  let c : F := M 0 1 / M 1 1
  have hfeq : Matrix.ProjGenLinGroup.mk M = alltop_transPGL c := by
    rw [alltop_transPGL, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨Units.mk0 (M 1 1)⁻¹ (inv_ne_zero hM11), Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.coe_scalar, hM10, hM00_eq_11, c,
        mul_inv_cancel₀ hM11, div_eq_mul_inv]
  refine ⟨c, fun hc0 ↦ hf1 (hfeq.trans (alltop_transPGL_eq_one_iff.mpr hc0)), hfeq⟩

private lemma alltopC_four_distinct_and_sum_zero {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {c a₁ a₂ : F} (hc0 : c ≠ 0) (h12 : a₁ ≠ a₂) (h12c : a₁ ≠ a₂ + c) :
    (a₁ ≠ a₁ + c ∧ a₂ ≠ a₂ + c ∧ a₁ + c ≠ a₂ ∧ a₁ + c ≠ a₂ + c) ∧
      ({a₁, a₁ + c, a₂, a₂ + c} : Finset F).card = 4 ∧
      (∑ z ∈ ({a₁, a₁ + c, a₂, a₂ + c} : Finset F), z) = 0 := by
  have ha₁c : a₁ ≠ a₁ + c := fun h ↦ hc0 <| by
    have := congrArg (a₁ + ·) h
    rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
    exact this.symm
  have ha₂c : a₂ ≠ a₂ + c := fun h ↦ hc0 <| by
    have := congrArg (a₂ + ·) h
    rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
    exact this.symm
  have h1c2 : a₁ + c ≠ a₂ := fun h ↦ h12c <| by
    calc a₁ = (a₁ + c) + c := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = a₂ + c := by rw [h]
  have h1c2c : a₁ + c ≠ a₂ + c := fun h ↦ h12 (add_right_cancel h)
  refine ⟨⟨ha₁c, ha₂c, h1c2, h1c2c⟩, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact ha₂c
    · simp [h1c2, h1c2c]
    · simp [ha₁c, h12, h12c]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · calc a₁ + ((a₁ + c) + (a₂ + (a₂ + c)))
        _ = (a₁ + a₁) + (a₂ + a₂) + (c + c) := by ring
        _ = 0 := by simp [CharTwo.add_self_eq_zero]
    · simp [ha₂c]
    · simp [h1c2, h1c2c]
    · simp [ha₁c, h12, h12c]

/-- Characterization of blocks $B \in \text{alltopBlocks}(F)$ whose stabilizer fixes $\infty$:
$B$ consists of $\infty$ together with $\{a_1, a_1 + c, a_2, a_2 + c\}$ for $c \in F^\times$ and
two distinct cosets of $\{0, c\}$ in $F$. -/
theorem alltopBlocks_fixing_projInfty_iff
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hm : Odd m)
    {B : Finset (ℙ F (Fin 2 → F))} :
    (B ∈ alltopBlocks F ∧ ∃ f : PGL(2, F), f ≠ 1 ∧
      (by classical exact B.image (f • ·)) = B ∧
      f • CircleGeometry.projInfty F = CircleGeometry.projInfty F) ↔
      ∃ (c : F) (_ : c ≠ 0) (a₁ a₂ : F),
        a₁ ≠ a₂ ∧ a₁ ≠ a₂ + c ∧
        B = (by classical exact {CircleGeometry.projChart a₁, CircleGeometry.projChart (a₁ + c),
          CircleGeometry.projChart a₂, CircleGeometry.projChart (a₂ + c),
          CircleGeometry.projInfty F}) := by
  classical
  have _ : CharP F 2 := alltopC_charP_two_of_card_eq_two_pow hF
  constructor
  · rintro ⟨hB, f, hf1, hBf, hInf⟩
    have hB5 : B.card = 5 := (mem_alltopBlocks.mp hB).1
    obtain ⟨hord, _, _, hγ_uniq⟩ :=
      pgl_orderOf_and_fixedPoint_of_card_five_fixed hF hm hB5 hf1 hBf
    have hf2 : f ^ 2 = 1 := by rw [← pow_orderOf_eq_one f, hord]
    obtain ⟨c, hc0, rfl⟩ := alltop_involution_fixing_projInfty_eq_trans hF hf1 hf2 hInf
    obtain ⟨α, β, γ, hγ, hαγ, hβγ, hαβ, hαfβ, hBeq⟩ :=
      pgl_eq_five_tuple_of_card_five_fixed hF hm hB5 hf1 hBf
    have hγ_inf : γ = CircleGeometry.projInfty F :=
      (hγ_uniq γ hγ).trans (hγ_uniq (CircleGeometry.projInfty F) hInf).symm
    subst hγ_inf
    obtain ⟨a₁, rfl⟩ := (alltopC_eq_projInfty_or_exists_projChart α).resolve_left hαγ
    obtain ⟨a₂, rfl⟩ := (alltopC_eq_projInfty_or_exists_projChart β).resolve_left hβγ
    rw [alltop_transPGL_smul_projChart, alltop_transPGL_smul_projChart] at hBeq
    rw [alltop_transPGL_smul_projChart] at hαfβ
    exact ⟨c, hc0, a₁, a₂, fun h ↦ hαβ (congrArg _ h), fun h ↦ hαfβ (congrArg _ h), hBeq⟩
  · rintro ⟨c, hc0, a₁, a₂, h12, h12c, rfl⟩
    let f : PGL(2, F) := alltop_transPGL c
    have hf1 : f ≠ 1 := mt alltop_transPGL_eq_one_iff.mp hc0
    have hInf : f • CircleGeometry.projInfty F = CircleGeometry.projInfty F :=
      alltop_transPGL_smul_projInfty c
    have hact (x : F) : f • CircleGeometry.projChart x = CircleGeometry.projChart (x + c) :=
      alltop_transPGL_smul_projChart c x
    have hswap (x : F) : f • CircleGeometry.projChart (x + c) = CircleGeometry.projChart x := by
      rw [hact, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hBf : ({CircleGeometry.projChart a₁, CircleGeometry.projChart (a₁ + c),
        CircleGeometry.projChart a₂, CircleGeometry.projChart (a₂ + c),
        CircleGeometry.projInfty F} : Finset _).image (f • ·) =
        {CircleGeometry.projChart a₁, CircleGeometry.projChart (a₁ + c),
        CircleGeometry.projChart a₂, CircleGeometry.projChart (a₂ + c),
        CircleGeometry.projInfty F} := by
      simp only [Finset.image_insert, Finset.image_singleton, hswap, hact, hInf]
      ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨⟨ha₁c, ha₂c, h1c2, h1c2c⟩, _, _⟩ :=
      alltopC_four_distinct_and_sum_zero hc0 h12 h12c
    have hcard5 : ({CircleGeometry.projChart a₁, CircleGeometry.projChart (a₁ + c),
        CircleGeometry.projChart a₂, CircleGeometry.projChart (a₂ + c),
        CircleGeometry.projInfty F} : Finset _).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair]
      · exact CircleGeometry.projChart_ne_projInfty _
      · simp only [Finset.mem_insert, Finset.mem_singleton, CircleGeometry.projChart_inj,
          CircleGeometry.projChart_ne_projInfty, not_or]; exact ⟨ha₂c, not_false⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, CircleGeometry.projChart_inj,
          CircleGeometry.projChart_ne_projInfty, not_or]; exact ⟨h1c2, h1c2c, not_false⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, CircleGeometry.projChart_inj,
          CircleGeometry.projChart_ne_projInfty, not_or]; exact ⟨ha₁c, h12, h12c, not_false⟩
    exact ⟨mem_alltopBlocks.mpr ⟨hcard5, f, hf1, hBf⟩, f, hf1, hBf, hInf⟩

private lemma alltop_involution_stabilizing_four_fin_eq
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hm : Odd m)
    {c a₁ a₂ : F} (hc0 : c ≠ 0) (h12 : a₁ ≠ a₂) (h12c : a₁ ≠ a₂ + c)
    {g : PGL(2, F)} (hg1 : g ≠ 1)
    (hBg : (by classical exact ({CircleGeometry.projChart a₁, CircleGeometry.projChart (a₁ + c),
      CircleGeometry.projChart a₂, CircleGeometry.projChart (a₂ + c),
      CircleGeometry.projInfty F} : Finset _).image (g • ·)) =
      (by classical exact {CircleGeometry.projChart a₁, CircleGeometry.projChart (a₁ + c),
      CircleGeometry.projChart a₂, CircleGeometry.projChart (a₂ + c),
      CircleGeometry.projInfty F})) :
    g = alltop_transPGL c ∨ g = alltop_transPGL (a₁ + a₂) ∨
      g = alltop_transPGL (a₁ + a₂ + c) := by
  classical
  have _ : CharP F 2 := alltopC_charP_two_of_card_eq_two_pow hF
  let B : Finset (ℙ F (Fin 2 → F)) :=
    {CircleGeometry.projChart a₁, CircleGeometry.projChart (a₁ + c),
     CircleGeometry.projChart a₂, CircleGeometry.projChart (a₂ + c),
     CircleGeometry.projInfty F}
  have hBg' : B.image (g • ·) = B := hBg
  have hB_mem : B ∈ alltopBlocks F :=
    ((alltopBlocks_fixing_projInfty_iff hF hm).mpr ⟨c, hc0, a₁, a₂, h12, h12c, rfl⟩).1
  have hB5 : B.card = 5 := (mem_alltopBlocks.mp hB_mem).1
  obtain ⟨hord, γ, hγ, hγ_uniq⟩ :=
    pgl_orderOf_and_fixedPoint_of_card_five_fixed hF hm hB5 hg1 hBg'
  have hg2 : g ^ 2 = 1 := by rw [← pow_orderOf_eq_one g, hord]
  have hg_inf : g • CircleGeometry.projInfty F = CircleGeometry.projInfty F := by
    by_contra hne_inf
    obtain ⟨α, β, γ', hγ', _, _, _, _, hBeq⟩ :=
      pgl_eq_five_tuple_of_card_five_fixed hF hm hB5 hg1 hBg'
    have hγ'_eq : γ' = γ := hγ_uniq γ' hγ'
    have hγ_mem : γ ∈ B := by rw [hBeq, ← hγ'_eq]; simp
    have hγ_ne_inf : γ ≠ CircleGeometry.projInfty F := fun h ↦ hne_inf (h ▸ hγ)
    obtain ⟨x, hx⟩ := (alltopC_eq_projInfty_or_exists_projChart γ).resolve_left hγ_ne_inf
    have hginf_mem : g • CircleGeometry.projInfty F ∈ B :=
      hBg' ▸ Finset.mem_image_of_mem _ (by simp [B])
    obtain ⟨y, hy⟩ :=
      (alltopC_eq_projInfty_or_exists_projChart (g • CircleGeometry.projInfty F)).resolve_left
        hne_inf
    have hxy : x ≠ y := fun h ↦ hγ_ne_inf <| by
      have : g • CircleGeometry.projInfty F = g • γ := (hy.trans (h ▸ hx.symm)).trans hγ.symm
      exact (MulAction.injective g this).symm
    obtain ⟨N, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    have hN_tr : N.1.trace = 0 := by
      have hg2' := hg2
      rw [sq, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_one,
        Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hg2'
      obtain ⟨k, hk⟩ := hg2'
      by_contra htr0
      have hch := alltopC_quad_eq_zero_of_gl N
      have hN2 : N.1 ^ 2 = k • (1 : Matrix (Fin 2) (Fin 2) F) := by
        rw [sq, ← Units.val_mul, ← hk]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar]
      rw [hN2] at hch
      have hsum : (N.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * N.1 +
          (k + N.1.det) • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
        calc (N.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * N.1 +
              (k + N.1.det) • (1 : Matrix (Fin 2) (Fin 2) F)
          _ = (k • (1 : Matrix (Fin 2) (Fin 2) F) +
                (N.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * N.1) +
                (N.1.det • (1 : Matrix (Fin 2) (Fin 2) F)) := by rw [add_smul]; abel
          _ = 0 := hch
      have hlin : (N.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * N.1 =
          (k + N.1.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        ext i j; exact CharTwo.add_eq_zero.mp (congrFun (congrFun hsum i) j)
      have hNscal : N.1 = ((k + N.1.det) / N.1.trace) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        ext i j; have hij := congrFun (congrFun hlin i) j
        simp only [Algebra.smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero] at hij ⊢
        split_ifs with h
        · subst h; simp only [↓reduceIte] at hij
          exact eq_div_of_mul_eq htr0 (mul_comm (N.1 i i) N.1.trace ▸ hij)
        · simp only [h, ↓reduceIte] at hij; exact (mul_eq_zero.mp hij).resolve_left htr0
      exact hg1 (Matrix.ProjGenLinGroup.mk_eq_one.mpr <|
        Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
          ⟨(k + N.1.det) / N.1.trace, by
            ext i j; have hij := congrFun (congrFun hNscal i) j
            fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar] using hij.symm⟩)
    have hN_inf := hy
    rw [CircleGeometry.projInfty_def, CircleGeometry.projChart_def,
      Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at hN_inf
    obtain ⟨t, ht⟩ := hN_inf
    have hN10 : N 1 0 = t.1 := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct] using (congrFun ht 1).symm
    have hN00 : N 0 0 = t.1 * y := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct] using (congrFun ht 0).symm
    have hN11 : N 1 1 = t.1 * y := by
      rw [← hN00]; exact (CharTwo.add_eq_zero.mp (by rwa [← Matrix.trace_fin_two])).symm
    have hN_x := hγ
    rw [hx, CircleGeometry.projChart_def, Projectivization.PGL.mk_smul_mk,
      Projectivization.mk_eq_mk_iff'] at hN_x
    obtain ⟨sx, hsx⟩ := hN_x
    have hsx1 : sx = t.1 * x + t.1 * y := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, hN10, hN11] using congrFun hsx 1
    have hsx0 : sx * x = t.1 * y * x + N 0 1 := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, hN00] using congrFun hsx 0
    have hN01 : N 0 1 = t.1 * x ^ 2 := by
      rw [hsx1] at hsx0
      have hadd : N 0 1 + t.1 * x ^ 2 = 0 := by
        calc N 0 1 + t.1 * x ^ 2
          _ = N 0 1 + t.1 * x ^ 2 +
              ((t.1 * y * x + t.1 * y * x) + (t.1 * y * x + t.1 * y * x)) := by
              simp [CharTwo.add_self_eq_zero]
          _ = (t.1 * y * x + N 0 1) + (t.1 * x + t.1 * y) * x + (t.1 * y * x + t.1 * y * x) := by
              ring
          _ = 0 := by rw [← hsx0, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
      exact CharTwo.add_eq_zero.mp hadd
    let S_fin : Finset F := {a₁, a₁ + c, a₂, a₂ + c}
    have hS_card : S_fin.card = 4 := by
      have hsub : S_fin.image CircleGeometry.projChart = B.erase (CircleGeometry.projInfty F) := by
        ext p; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton, S_fin, B]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨CircleGeometry.projChart_ne_projInfty z,
            by rcases hz with rfl | rfl | rfl | rfl <;> simp⟩
        · rintro ⟨hne, hp⟩
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact ⟨a₁, by simp, rfl⟩
          · exact ⟨a₁ + c, by simp, rfl⟩
          · exact ⟨a₂, by simp, rfl⟩
          · exact ⟨a₂ + c, by simp, rfl⟩
          · exact absurd rfl hne
      have := congrArg Finset.card hsub
      rw [Finset.card_image_of_injective _ CircleGeometry.projChart_injective,
        Finset.card_erase_of_mem (by simp [B]), hB5] at this
      exact this
    have hx_mem : x ∈ S_fin := by
      have : CircleGeometry.projChart x ∈ B := hx ▸ hγ_mem
      simp only [Finset.mem_insert, Finset.mem_singleton, CircleGeometry.projChart_inj,
        CircleGeometry.projChart_ne_projInfty, or_false, B, S_fin] at this ⊢
      exact this
    have hy_mem : y ∈ S_fin := by
      have : CircleGeometry.projChart y ∈ B := hy ▸ hginf_mem
      simp only [Finset.mem_insert, Finset.mem_singleton, CircleGeometry.projChart_inj,
        CircleGeometry.projChart_ne_projInfty, or_false, B, S_fin] at this ⊢
      exact this
    let R_fin := (S_fin.erase x).erase y
    have hR_card : R_fin.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy_mem⟩),
        Finset.card_erase_of_mem hx_mem, hS_card]
    obtain ⟨u, v, huv, hR_eq⟩ := Finset.card_eq_two.mp hR_card
    have hu_mem : u ∈ S_fin := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      (hR_eq ▸ Finset.mem_insert_self u {v}))
    have hux : u ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase
      (hR_eq ▸ Finset.mem_insert_self u {v}))
    have huy : u ≠ y := Finset.ne_of_mem_erase (hR_eq ▸ Finset.mem_insert_self u {v})
    have hvx : v ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase
      (hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    have hvy : v ≠ y := Finset.ne_of_mem_erase (hR_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self v))
    have hS_eq : S_fin = {x, y, u, v} := by
      ext z
      by_cases hzx : z = x
      · subst hzx; simp [hx_mem]
      · by_cases hzy : z = y
        · subst hzy; simp [hy_mem]
        · have hz_iff : z ∈ R_fin ↔ z ∈ S_fin := by simp [R_fin, hzx, hzy]
          rw [← hz_iff, hR_eq]; simp [hzx, hzy]
    have hsum_zero : x + y + u + v = 0 := by
      have hsum1 : ∑ z ∈ S_fin, z = 0 := (alltopC_four_distinct_and_sum_zero hc0 h12 h12c).2.2
      have hsum2 : ∑ z ∈ S_fin, z = x + y + u + v := by
        rw [hS_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · simp [huv]
        · simp [huy.symm, hvy.symm]
        · simp [hxy, hux.symm, hvx.symm]
      exact hsum2.symm.trans hsum1
    have hgu_eq_v : (Matrix.ProjGenLinGroup.mk N : PGL(2, F)) • CircleGeometry.projChart u =
        CircleGeometry.projChart v := by
      have hguB : (Matrix.ProjGenLinGroup.mk N : PGL(2, F)) • CircleGeometry.projChart u ∈ B := by
        refine hBg' ▸ Finset.mem_image_of_mem _ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, S_fin] at hu_mem
        rcases hu_mem with rfl | rfl | rfl | rfl <;> simp [B]
      have hgu_ne_inf : (Matrix.ProjGenLinGroup.mk N : PGL(2, F)) • CircleGeometry.projChart u ≠
          CircleGeometry.projInfty F := fun h ↦ huy <| CircleGeometry.projChart_inj.mp <| by
        have hinv := congrArg ((Matrix.ProjGenLinGroup.mk N : PGL(2, F)) • ·) h
        rw [← mul_smul, ← sq, hg2, one_smul] at hinv
        exact hinv.trans hy
      have hgu_ne_x : (Matrix.ProjGenLinGroup.mk N : PGL(2, F)) • CircleGeometry.projChart u ≠
          CircleGeometry.projChart x := fun h ↦ hux <| CircleGeometry.projChart_inj.mp <|
        MulAction.injective (Matrix.ProjGenLinGroup.mk N : PGL(2, F)) (h.trans (hx ▸ hγ.symm))
      have hgu_ne_y : (Matrix.ProjGenLinGroup.mk N : PGL(2, F)) • CircleGeometry.projChart u ≠
          CircleGeometry.projChart y := fun h ↦ CircleGeometry.projChart_ne_projInfty u <|
        MulAction.injective (Matrix.ProjGenLinGroup.mk N : PGL(2, F)) (h.trans hy.symm)
      have hgu_ne_u : (Matrix.ProjGenLinGroup.mk N : PGL(2, F)) • CircleGeometry.projChart u ≠
          CircleGeometry.projChart u := fun h ↦ hux <| CircleGeometry.projChart_inj.mp <|
        (hγ_uniq _ h).trans hx
      obtain ⟨w, hw⟩ := (alltopC_eq_projInfty_or_exists_projChart _).resolve_left hgu_ne_inf
      have hwS : w ∈ S_fin := by
        have hwB : CircleGeometry.projChart w ∈ B := hw ▸ hguB
        simp only [Finset.mem_insert, Finset.mem_singleton, CircleGeometry.projChart_inj,
          CircleGeometry.projChart_ne_projInfty, or_false, B, S_fin] at hwB ⊢
        exact hwB
      rw [hS_eq] at hwS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with rfl | rfl | rfl | rfl
      · exact absurd hw hgu_ne_x
      · exact absurd hw hgu_ne_y
      · exact absurd hw hgu_ne_u
      · exact hw
    rw [CircleGeometry.projChart_def, CircleGeometry.projChart_def,
      Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff'] at hgu_eq_v
    obtain ⟨su, hsu⟩ := hgu_eq_v
    have hsu1 : su = t.1 * u + t.1 * y := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, hN10, hN11] using congrFun hsu 1
    have hsu0 : su * v = t.1 * y * u + t.1 * x ^ 2 := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, hN00, hN01] using congrFun hsu 0
    rw [hsu1] at hsu0
    have hrel_uv : u * v + y * (u + v) + x ^ 2 = 0 := by
      have ht_mul : t.1 * (u * v + y * (u + v) + x ^ 2) = 0 := by
        calc t.1 * (u * v + y * (u + v) + x ^ 2)
          _ = (t.1 * u + t.1 * y) * v + (t.1 * y * u + t.1 * x ^ 2) := by ring
          _ = 0 := by rw [hsu0, CharTwo.add_self_eq_zero]
      exact (mul_eq_zero.mp ht_mul).resolve_left t.ne_zero
    have huv_sum : u + v = x + y := by
      have hadd : (u + v) + (x + y) = 0 := by
        calc (u + v) + (x + y) = x + y + u + v := by ring
          _ = 0 := hsum_zero
      exact CharTwo.add_eq_zero.mp hadd
    have hxy0 : x + y ≠ 0 := fun h0 ↦ hxy (CharTwo.add_eq_zero.mp h0)
    let s : F := (u + x) / (x + y)
    have hu_s : u = x + s * (x + y) := by
      have hmul : s * (x + y) = u + x := div_mul_cancel₀ _ hxy0
      rw [hmul, add_comm u x, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hv_s : v = y + s * (x + y) := by
      calc v = u + (u + v) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        _ = u + (x + y) := by rw [huv_sum]
        _ = (x + s * (x + y)) + (x + y) := by rw [hu_s]
        _ = (x + x) + (y + s * (x + y)) := by ring
        _ = y + s * (x + y) := by rw [CharTwo.add_self_eq_zero, zero_add]
    have hs_quad : s ^ 2 + s + 1 = 0 := by
      have hprod : (s ^ 2 + s + 1) * (x + y) ^ 2 = 0 := by
        have hmul_c : (x + s * (x + y)) * (y + s * (x + y)) + y * (x + y) + x ^ 2 =
            (s ^ 2 + s + 1) * (x + y) ^ 2 := by ring
        rw [← hmul_c, ← hu_s, ← hv_s, ← huv_sum]
        exact hrel_uv
      exact (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 2 hxy0)
    have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_quad
    have hs1 : s ≠ 1 := fun h1 ↦ by simp [h1, CharTwo.add_self_eq_zero] at hs_quad
    let su' : Fˣ := Units.mk0 s hs0
    have hs3 : su' ^ 3 = 1 := Units.ext <| by
      have h3 : s ^ 3 + 1 = 0 := by
        have hsub : s ^ 3 - 1 = (s - 1) * (s ^ 2 + s + 1) := by ring
        rw [← CharTwo.sub_eq_add, hsub, hs_quad, mul_zero]
      simpa [su'] using CharTwo.add_eq_zero.mp h3
    have hord3 : orderOf su' = 3 := orderOf_eq_prime hs3 (fun h ↦ hs1 (congrArg Units.val h))
    have hdvd3 : 3 ∣ 2 ^ m - 1 := by
      have hcard := orderOf_dvd_card (x := su')
      rwa [hord3, Fintype.card_units, hF] at hcard
    exact alltopC_not_three_dvd_two_pow_sub_one_of_odd hm hdvd3
  obtain ⟨d, hd0, rfl⟩ := alltop_involution_fixing_projInfty_eq_trans hF hg1 hg2 hg_inf
  have hmem : CircleGeometry.projChart (a₁ + d) ∈ B := by
    rw [← alltop_transPGL_smul_projChart, ← hBg']
    exact Finset.mem_image_of_mem _ (by simp [B])
  simp only [Finset.mem_insert, Finset.mem_singleton, CircleGeometry.projChart_inj,
    CircleGeometry.projChart_ne_projInfty, or_false, B] at hmem
  rcases hmem with h | h | h | h
  · exfalso; apply hd0
    have := congrArg (a₁ + ·) h
    rwa [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
  · left; congr 1; exact add_left_cancel h
  · right; left; congr 1
    calc d = a₁ + (a₁ + d) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      _ = a₁ + a₂ := by rw [h]
  · right; right; congr 1
    calc d = a₁ + (a₁ + d) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      _ = a₁ + (a₂ + c) := by rw [h]
      _ = a₁ + a₂ + c := by rw [add_assoc]

/-- Every block $B \in \text{alltopBlocks}(F)$ has a unique point fixed by its non-trivial
stabilizer (when $|F| = 2^m$ with $m$ odd), which is the unique fixed point of every non-identity
element stabilizing $B$. -/
theorem existsUnique_fixedPoint_of_mem_alltopBlocks
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hm : Odd m)
    {B : Finset (ℙ F (Fin 2 → F))} (hB : B ∈ alltopBlocks F) :
    ∃! γ : ℙ F (Fin 2 → F), ∀ f : PGL(2, F), f ≠ 1 →
      (by classical exact B.image (f • ·)) = B → f • γ = γ := by
  classical
  have _ : CharP F 2 := alltopC_charP_two_of_card_eq_two_pow hF
  obtain ⟨hB5, f₀, hf₀1, hBf₀⟩ := mem_alltopBlocks.mp hB
  obtain ⟨hord₀, γ, hγ, hγ_uniq⟩ :=
    pgl_orderOf_and_fixedPoint_of_card_five_fixed hF hm hB5 hf₀1 hBf₀
  have hf₀2 : f₀ ^ 2 = 1 := by rw [← pow_orderOf_eq_one f₀, hord₀]
  obtain ⟨h, hconj, _, _⟩ := pgl_involution_conj_upper hF hf₀1 hf₀2
  have hγ_inf : h • γ = CircleGeometry.projInfty F := by
    have hfix_U : (h * f₀ * h⁻¹) • (h • γ) = h • γ := by simp [mul_smul, hγ]
    rw [hconj] at hfix_U
    have hU_inf : alltop_transPGL (1 : F) • CircleGeometry.projInfty F =
        CircleGeometry.projInfty F := alltop_transPGL_smul_projInfty 1
    have hU_sq : alltop_transPGL (1 : F) ^ 2 = 1 := by
      rw [sq, alltop_transPGL, ← map_mul]
      convert Matrix.ProjGenLinGroup.mk_one using 2
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, CharTwo.add_self_eq_zero]
    obtain ⟨_, _, ⟨_, _, hu_uniq⟩, _⟩ := pgl_involution_conj_upper hF
      (mt alltop_transPGL_eq_one_iff.mp (one_ne_zero : (1 : F) ≠ 0)) hU_sq
    exact (hu_uniq (h • γ) hfix_U).trans (hu_uniq _ hU_inf).symm
  let B' := B.image (h • ·)
  have hB'5 : B'.card = 5 := by rw [Finset.card_image_of_injective _ (MulAction.injective _), hB5]
  have hB'_fix : B'.image ((h * f₀ * h⁻¹) • ·) = B' := by
    ext p; simp only [Finset.mem_image, B']
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨f₀ • q, hBf₀ ▸ Finset.mem_image_of_mem _ hq, by simp [mul_smul]⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hBf₀.symm ▸ hq)
      exact ⟨h • r, ⟨r, hr, rfl⟩, by simp [mul_smul]⟩
  have hconj_ne1 : h * f₀ * h⁻¹ ≠ 1 := fun h0 ↦ hf₀1 (by
    calc f₀ = h⁻¹ * (h * f₀ * h⁻¹) * h := by group
      _ = 1 := by rw [h0]; group)
  have hB'_mem : B' ∈ alltopBlocks F :=
    mem_alltopBlocks.mpr ⟨hB'5, h * f₀ * h⁻¹, hconj_ne1, hB'_fix⟩
  have hB'_inf_fix : (h * f₀ * h⁻¹) • CircleGeometry.projInfty F = CircleGeometry.projInfty F := by
    rw [← hγ_inf]; simp [mul_smul, hγ]
  obtain ⟨c, hc0, a₁, a₂, h12, h12c, hB'_eq⟩ :=
    (alltopBlocks_fixing_projInfty_iff hF hm).mp
      ⟨hB'_mem, h * f₀ * h⁻¹, hconj_ne1, hB'_fix, hB'_inf_fix⟩
  refine ⟨γ, fun f hf1 hBf ↦ ?_, fun γ' hγ' ↦ hγ_uniq γ' (hγ' f₀ hf₀1 hBf₀)⟩
  let g := h * f * h⁻¹
  have hg1 : g ≠ 1 := fun h0 ↦ hf1 (by
    calc f = h⁻¹ * g * h := by dsimp only [g]; group
      _ = 1 := by rw [h0]; group)
  have hB'g : B'.image (g • ·) = B' := by
    ext p; simp only [Finset.mem_image, B']
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨f • q, hBf ▸ Finset.mem_image_of_mem _ hq, by simp [g, mul_smul]⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hBf.symm ▸ hq)
      exact ⟨h • r, ⟨r, hr, rfl⟩, by simp [g, mul_smul]⟩
  rw [hB'_eq] at hB'g
  have hg_cases := alltop_involution_stabilizing_four_fin_eq hF hm hc0 h12 h12c hg1 hB'g
  have hg_inf : g • CircleGeometry.projInfty F = CircleGeometry.projInfty F := by
    rcases hg_cases with h_eq | h_eq | h_eq <;> rw [h_eq] <;> exact alltop_transPGL_smul_projInfty _
  rw [← hγ_inf] at hg_inf
  exact MulAction.injective h (by simpa [g, mul_smul] using hg_inf)

/-- Every block $B \in \text{alltopBlocks}(F)$ has setwise stabilizer in $\mathrm{PGL}(2, F)$ of
order $4$. -/
theorem card_stabilizer_of_mem_alltopBlocks
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hm : Odd m)
    {B : Finset (ℙ F (Fin 2 → F))} (hB : B ∈ alltopBlocks F) :
    Nat.card (MulAction.stabilizer PGL(2, F) (B : Set (ℙ F (Fin 2 → F)))) = 4 := by
  classical
  have _ : CharP F 2 := alltopC_charP_two_of_card_eq_two_pow hF
  obtain ⟨hB5, f₀, hf₀1, hBf₀⟩ := mem_alltopBlocks.mp hB
  obtain ⟨hord₀, _, _, _⟩ :=
    pgl_orderOf_and_fixedPoint_of_card_five_fixed hF hm hB5 hf₀1 hBf₀
  have hf₀2 : f₀ ^ 2 = 1 := by rw [← pow_orderOf_eq_one f₀, hord₀]
  obtain ⟨h, hconj, _, _⟩ := pgl_involution_conj_upper hF hf₀1 hf₀2
  let B' := B.image (h • ·)
  have hB'_set : (B' : Set (ℙ F (Fin 2 → F))) = h • (B : Set (ℙ F (Fin 2 → F))) := by
    ext p; simp [B', Set.mem_smul_set]
  have hstab_equiv :
      MulAction.stabilizer PGL(2, F) (B : Set (ℙ F (Fin 2 → F))) ≃
        MulAction.stabilizer PGL(2, F) (B' : Set (ℙ F (Fin 2 → F))) :=
    { toFun := fun g ↦ ⟨h * g.1 * h⁻¹, by
        rw [MulAction.mem_stabilizer_iff, hB'_set, mul_smul, mul_smul, inv_smul_smul,
          MulAction.mem_stabilizer_iff.mp g.2]⟩
      invFun := fun g ↦ ⟨h⁻¹ * g.1 * h, by
        rw [MulAction.mem_stabilizer_iff]
        have hg : g.1 • (h • (B : Set (ℙ F (Fin 2 → F)))) = h • (B : Set (ℙ F (Fin 2 → F))) := by
          simpa [hB'_set] using MulAction.mem_stabilizer_iff.mp g.2
        calc (h⁻¹ * g.1 * h) • (B : Set (ℙ F (Fin 2 → F)))
          _ = h⁻¹ • (g.1 • (h • (B : Set (ℙ F (Fin 2 → F))))) := by simp [mul_smul]
          _ = (B : Set (ℙ F (Fin 2 → F))) := by rw [hg, inv_smul_smul]⟩
      left_inv := fun g ↦ Subtype.ext (by group)
      right_inv := fun g ↦ Subtype.ext (by group) }
  rw [Nat.card_congr hstab_equiv]
  have hB'5 : B'.card = 5 := by rw [Finset.card_image_of_injective _ (MulAction.injective _), hB5]
  have hB'_fix : B'.image ((h * f₀ * h⁻¹) • ·) = B' := by
    ext p; simp only [Finset.mem_image, B']
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨f₀ • q, hBf₀ ▸ Finset.mem_image_of_mem _ hq, by simp [mul_smul]⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hBf₀.symm ▸ hq)
      exact ⟨h • r, ⟨r, hr, rfl⟩, by simp [mul_smul]⟩
  have hB'_inf_fix : (h * f₀ * h⁻¹) • CircleGeometry.projInfty F = CircleGeometry.projInfty F := by
    rw [hconj]; exact alltop_transPGL_smul_projInfty 1
  have hconj_ne1 : h * f₀ * h⁻¹ ≠ 1 := fun h0 ↦ hf₀1 (by
    calc f₀ = h⁻¹ * (h * f₀ * h⁻¹) * h := by group
      _ = 1 := by rw [h0]; group)
  have hB'_mem : B' ∈ alltopBlocks F :=
    mem_alltopBlocks.mpr ⟨hB'5, h * f₀ * h⁻¹, hconj_ne1, hB'_fix⟩
  obtain ⟨c, hc0, a₁, a₂, h12, h12c, hB'_eq⟩ :=
    (alltopBlocks_fixing_projInfty_iff hF hm).mp
      ⟨hB'_mem, h * f₀ * h⁻¹, hconj_ne1, hB'_fix, hB'_inf_fix⟩
  have hstab_iff (g : PGL(2, F)) :
      g ∈ MulAction.stabilizer PGL(2, F) (B' : Set (ℙ F (Fin 2 → F))) ↔
        g = 1 ∨ g = alltop_transPGL c ∨ g = alltop_transPGL (a₁ + a₂) ∨
          g = alltop_transPGL (a₁ + a₂ + c) := by
    have hset_eq : g ∈ MulAction.stabilizer PGL(2, F) (B' : Set (ℙ F (Fin 2 → F))) ↔
        B'.image (g • ·) = B' := by
      rw [MulAction.mem_stabilizer_iff, ← Finset.coe_inj]
      simp [Set.ext_iff, Set.mem_smul_set]
    rw [hset_eq, hB'_eq]
    constructor
    · intro hBg
      by_cases hg1 : g = 1
      · exact Or.inl hg1
      · exact Or.inr (alltop_involution_stabilizing_four_fin_eq hF hm hc0 h12 h12c hg1 hBg)
    · rintro (rfl | rfl | rfl | rfl)
      · simp
      · ext p; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨q, hq, rfl⟩
          rcases hq with rfl | rfl | rfl | rfl | rfl <;>
            simp [alltop_transPGL_smul_projChart, alltop_transPGL_smul_projInfty, add_assoc,
              CharTwo.add_self_eq_zero]
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact ⟨CircleGeometry.projChart (a₁ + c), by simp, by
              rw [alltop_transPGL_smul_projChart, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
          · exact ⟨CircleGeometry.projChart a₁, by simp, alltop_transPGL_smul_projChart c a₁⟩
          · exact ⟨CircleGeometry.projChart (a₂ + c), by simp, by
              rw [alltop_transPGL_smul_projChart, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
          · exact ⟨CircleGeometry.projChart a₂, by simp, alltop_transPGL_smul_projChart c a₂⟩
          · exact ⟨CircleGeometry.projInfty F, by simp, alltop_transPGL_smul_projInfty c⟩
      · ext p; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        have h1 : a₁ + (a₁ + a₂) = a₂ := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        have h2 : a₂ + (a₁ + a₂) = a₁ := by
          rw [add_comm a₁ a₂, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        have h3 : (a₁ + c) + (a₁ + a₂) = a₂ + c := by
          calc (a₁ + c) + (a₁ + a₂) = (a₁ + a₁) + (a₂ + c) := by ring
            _ = a₂ + c := by rw [CharTwo.add_self_eq_zero, zero_add]
        have h4 : (a₂ + c) + (a₁ + a₂) = a₁ + c := by
          calc (a₂ + c) + (a₁ + a₂) = (a₂ + a₂) + (a₁ + c) := by ring
            _ = a₁ + c := by rw [CharTwo.add_self_eq_zero, zero_add]
        constructor
        · rintro ⟨q, hq, rfl⟩
          rcases hq with rfl | rfl | rfl | rfl | rfl <;>
            simp [alltop_transPGL_smul_projChart, alltop_transPGL_smul_projInfty, h1, h2, h3, h4]
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact ⟨CircleGeometry.projChart a₂, by simp, by
              rw [alltop_transPGL_smul_projChart, h2]⟩
          · exact ⟨CircleGeometry.projChart (a₂ + c), by simp, by
              rw [alltop_transPGL_smul_projChart, h4]⟩
          · exact ⟨CircleGeometry.projChart a₁, by simp, by
              rw [alltop_transPGL_smul_projChart, h1]⟩
          · exact ⟨CircleGeometry.projChart (a₁ + c), by simp, by
              rw [alltop_transPGL_smul_projChart, h3]⟩
          · exact ⟨CircleGeometry.projInfty F, by simp, alltop_transPGL_smul_projInfty _⟩
      · ext p; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        have h1 : a₁ + (a₁ + a₂ + c) = a₂ + c := by
          calc a₁ + (a₁ + a₂ + c) = (a₁ + a₁) + (a₂ + c) := by ring
            _ = a₂ + c := by rw [CharTwo.add_self_eq_zero, zero_add]
        have h2 : (a₂ + c) + (a₁ + a₂ + c) = a₁ := by
          calc (a₂ + c) + (a₁ + a₂ + c) = (a₂ + a₂) + (c + c) + a₁ := by ring
            _ = a₁ := by simp [CharTwo.add_self_eq_zero]
        have h3 : (a₁ + c) + (a₁ + a₂ + c) = a₂ := by
          calc (a₁ + c) + (a₁ + a₂ + c) = (a₁ + a₁) + (c + c) + a₂ := by ring
            _ = a₂ := by simp [CharTwo.add_self_eq_zero]
        have h4 : a₂ + (a₁ + a₂ + c) = a₁ + c := by
          calc a₂ + (a₁ + a₂ + c) = (a₂ + a₂) + (a₁ + c) := by ring
            _ = a₁ + c := by rw [CharTwo.add_self_eq_zero, zero_add]
        constructor
        · rintro ⟨q, hq, rfl⟩
          rcases hq with rfl | rfl | rfl | rfl | rfl <;>
            simp [alltop_transPGL_smul_projChart, alltop_transPGL_smul_projInfty, h1, h2, h3, h4]
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact ⟨CircleGeometry.projChart (a₂ + c), by simp, by
              rw [alltop_transPGL_smul_projChart, h2]⟩
          · exact ⟨CircleGeometry.projChart a₂, by simp, by
              rw [alltop_transPGL_smul_projChart, h4]⟩
          · exact ⟨CircleGeometry.projChart (a₁ + c), by simp, by
              rw [alltop_transPGL_smul_projChart, h3]⟩
          · exact ⟨CircleGeometry.projChart a₁, by simp, by
              rw [alltop_transPGL_smul_projChart, h1]⟩
          · exact ⟨CircleGeometry.projInfty F, by simp, alltop_transPGL_smul_projInfty _⟩
  let S4 : Finset PGL(2, F) :=
    {1, alltop_transPGL c, alltop_transPGL (a₁ + a₂), alltop_transPGL (a₁ + a₂ + c)}
  have hS4_card : S4.card = 4 := by
    have htrans_inj : Function.Injective (alltop_transPGL (F := F)) := fun x y hxy ↦ by
      have := congrArg (· • CircleGeometry.projChart (0 : F)) hxy
      simpa [alltop_transPGL_smul_projChart] using this
    have hd1 : a₁ + a₂ ≠ 0 := fun h0 ↦ h12 (CharTwo.add_eq_zero.mp h0)
    have hd2 : a₁ + a₂ + c ≠ 0 := fun h0 ↦
      h12c (CharTwo.add_eq_zero.mp (by rw [← add_assoc]; exact h0))
    have hc_ne_d1 : c ≠ a₁ + a₂ := fun h ↦ h12c <| by
      calc a₁ = a₁ + (a₂ + a₂) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (a₁ + a₂) + a₂ := by rw [add_assoc]
        _ = a₂ + c := by rw [← h, add_comm]
    have hc_ne_d2 : c ≠ a₁ + a₂ + c := fun h ↦ hd1 <| by
      have := congrArg (· + c) h
      rw [CharTwo.add_self_eq_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
      exact this.symm
    have hd1_ne_d2 : a₁ + a₂ ≠ a₁ + a₂ + c := fun h ↦ hc0 <| by
      have := congrArg ((a₁ + a₂) + ·) h
      rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
      exact this.symm
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact htrans_inj.ne hd1_ne_d2
    · simp only [Finset.mem_insert, Finset.mem_singleton, htrans_inj.eq_iff, not_or]
      exact ⟨hc_ne_d1, hc_ne_d2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm (mt alltop_transPGL_eq_one_iff.mp hc0),
        Ne.symm (mt alltop_transPGL_eq_one_iff.mp hd1),
        Ne.symm (mt alltop_transPGL_eq_one_iff.mp hd2)⟩
  have hbi : Nat.card (MulAction.stabilizer PGL(2, F) (B' : Set (ℙ F (Fin 2 → F)))) = S4.card := by
    have hcard_S4 : Nat.card S4 = S4.card := by simp [Nat.card_eq_fintype_card]
    rw [← hcard_S4]
    refine Nat.card_congr
      { toFun := fun g ↦ ⟨g.1, by
          simp only [S4, Finset.mem_insert, Finset.mem_singleton]
          exact (hstab_iff g.1).mp g.2⟩
        invFun := fun g ↦ ⟨g.1, (hstab_iff g.1).mpr (by
          have hg2 := g.2
          simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg2
          exact hg2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact hbi.trans hS4_card

/-- Keranen–Kreher block count: for $|F| = 2^m$ with $m$ odd, the total number of Alltop short-orbit
blocks is $\binom{2^m + 1}{4}$. -/
theorem card_alltopBlocks
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hm : Odd m) :
    (alltopBlocks F).card = (Fintype.card F + 1).choose 4 := by
  classical
  have _ : CharP F 2 := alltopC_charP_two_of_card_eq_two_pow hF
  let fixPt (B : Finset (ℙ F (Fin 2 → F))) : ℙ F (Fin 2 → F) :=
    if hB : B ∈ alltopBlocks F then
      Classical.choose (existsUnique_fixedPoint_of_mem_alltopBlocks hF hm hB)
    else CircleGeometry.projInfty F
  have hfixPt_spec {B : Finset (ℙ F (Fin 2 → F))} (hB : B ∈ alltopBlocks F) :
      ∀ f : PGL(2, F), f ≠ 1 → B.image (f • ·) = B → f • fixPt B = fixPt B := by
    simp only [fixPt, dite_eq_left hB]
    exact (Classical.choose_spec (existsUnique_fixedPoint_of_mem_alltopBlocks hF hm hB)).1
  have hfixPt_eq {B : Finset (ℙ F (Fin 2 → F))} (hB : B ∈ alltopBlocks F)
      {γ : ℙ F (Fin 2 → F)} (hγ : ∀ f : PGL(2, F), f ≠ 1 → B.image (f • ·) = B → f • γ = γ) :
      fixPt B = γ := by
    simp only [fixPt, dite_eq_left hB]
    exact ((Classical.choose_spec
      (existsUnique_fixedPoint_of_mem_alltopBlocks hF hm hB)).2 γ hγ).symm
  have hfixPt_smul (h : PGL(2, F)) {B : Finset (ℙ F (Fin 2 → F))} (hB : B ∈ alltopBlocks F) :
      B.image (h • ·) ∈ alltopBlocks F ∧ fixPt (B.image (h • ·)) = h • fixPt B := by
    obtain ⟨hB5, f₀, hf₀1, hBf₀⟩ := mem_alltopBlocks.mp hB
    have hBh5 : (B.image (h • ·)).card = 5 := by
      rw [Finset.card_image_of_injective _ (MulAction.injective _), hB5]
    have hBh_mem : B.image (h • ·) ∈ alltopBlocks F := mem_alltopBlocks.mpr
      ⟨hBh5, h * f₀ * h⁻¹, fun h0 ↦ hf₀1 (by
        calc f₀ = h⁻¹ * (h * f₀ * h⁻¹) * h := by group
          _ = 1 := by rw [h0]; group), by
        ext p; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          exact ⟨f₀ • q, hBf₀ ▸ Finset.mem_image_of_mem _ hq, by simp [mul_smul]⟩
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hBf₀.symm ▸ hq)
          exact ⟨h • r, ⟨r, hr, rfl⟩, by simp [mul_smul]⟩⟩
    refine ⟨hBh_mem, hfixPt_eq hBh_mem fun g hg1 hBg ↦ ?_⟩
    have hconj_ne : h⁻¹ * g * h ≠ 1 := fun h0 ↦ hg1 (by
      calc g = h * (h⁻¹ * g * h) * h⁻¹ := by group
        _ = 1 := by rw [h0]; group)
    have hB_conj : B.image ((h⁻¹ * g * h) • ·) = B := by
      ext p; simp only [Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hgq : g • (h • q) ∈ B.image (h • ·) := hBg ▸ Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ hq)
        rcases Finset.mem_image.mp hgq with ⟨r, hr, hreq⟩
        have : (h⁻¹ * g * h) • q = r := by
          calc (h⁻¹ * g * h) • q = h⁻¹ • (g • (h • q)) := by simp [mul_smul]
            _ = h⁻¹ • (h • r) := by rw [hreq]
            _ = r := inv_smul_smul h r
        rwa [this]
      · intro hp
        have hmem_bh : h • p ∈ B.image (h • ·) := Finset.mem_image_of_mem (h • ·) hp
        rw [← hBg] at hmem_bh
        obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hmem_bh
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨r, hr, by simp [mul_smul, hqeq]⟩
    have hfix := hfixPt_spec hB (h⁻¹ * g * h) hconj_ne hB_conj
    calc g • (h • fixPt B) = h • ((h⁻¹ * g * h) • fixPt B) := by simp [mul_smul]
      _ = h • fixPt B := by rw [hfix]
  let fib (γ : ℙ F (Fin 2 → F)) : Finset (Finset (ℙ F (Fin 2 → F))) :=
    (alltopBlocks F).filter (fun B ↦ fixPt B = γ)
  have hfib_card_eq (γ : ℙ F (Fin 2 → F)) :
      (fib γ).card = (fib (CircleGeometry.projInfty F)).card := by
    have htrans : ∃ h : PGL(2, F), h • CircleGeometry.projInfty F = γ := by
      by_cases hγ : γ = CircleGeometry.projInfty F
      · exact ⟨1, by simp [hγ]⟩
      · obtain ⟨x, rfl⟩ := (alltopC_eq_projInfty_or_exists_projChart γ).resolve_left hγ
        let M : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![x, 1], ![1, 0]])
          (by simp [Matrix.det_fin_two])
        refine ⟨Matrix.ProjGenLinGroup.mk M, ?_⟩
        rw [CircleGeometry.projInfty_def, CircleGeometry.projChart_def,
          Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff']
        exact ⟨1, funext <| Fin.forall_fin_two.mpr
          ⟨by simp [M, Units.smul_def], by simp [M, Units.smul_def]⟩⟩
    obtain ⟨h, hh⟩ := htrans
    refine Finset.card_bij (fun B _ ↦ B.image (h⁻¹ • ·)) ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBm, hBfix⟩
      obtain ⟨hB'm, hB'fix⟩ := hfixPt_smul h⁻¹ hBm
      exact Finset.mem_filter.mpr ⟨hB'm, by rw [hB'fix, hBfix, ← hh, inv_smul_smul]⟩
    · intro B₁ _ B₂ _ heq
      ext p; constructor <;> intro hp
      · have : h⁻¹ • p ∈ B₂.image (h⁻¹ • ·) := heq ▸ Finset.mem_image_of_mem _ hp
        rcases Finset.mem_image.mp this with ⟨q, hq, hqp⟩
        rwa [← MulAction.injective h⁻¹ hqp]
      · have : h⁻¹ • p ∈ B₁.image (h⁻¹ • ·) := heq.symm ▸ Finset.mem_image_of_mem _ hp
        rcases Finset.mem_image.mp this with ⟨q, hq, hqp⟩
        rwa [← MulAction.injective h⁻¹ hqp]
    · intro B' hB'
      rcases Finset.mem_filter.mp hB' with ⟨hB'm, hB'fix⟩
      obtain ⟨hBm, hBfix⟩ := hfixPt_smul h hB'm
      refine ⟨B'.image (h • ·), Finset.mem_filter.mpr ⟨hBm, by rw [hBfix, hB'fix, hh]⟩, ?_⟩
      ext p; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hpq⟩ ↦ by rw [← hpq, inv_smul_smul]; exact hq,
        fun hp ↦ ⟨h • p, ⟨p, hp, rfl⟩, inv_smul_smul h p⟩⟩
  have htotal : (alltopBlocks F).card =
      Fintype.card (ℙ F (Fin 2 → F)) * (fib (CircleGeometry.projInfty F)).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fixPt) (s := alltopBlocks F) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hpart]
    have hsum : ∑ γ : ℙ F (Fin 2 → F), (fib γ).card =
        ∑ _ : ℙ F (Fin 2 → F), (fib (CircleGeometry.projInfty F)).card :=
      Finset.sum_congr rfl fun γ _ ↦ hfib_card_eq γ
    simpa [fib, Finset.sum_const, smul_eq_mul] using hsum
  let zeroSum4 : Finset (Finset F) :=
    (Finset.univ.powersetCard 4).filter (fun S ↦ ∑ x ∈ S, x = 0)
  have hfib_inf_eq_zeroSum4 : (fib (CircleGeometry.projInfty F)).card = zeroSum4.card := by
    refine Finset.card_bij (fun B _ ↦ (Finset.univ : Finset F).filter
        (fun x ↦ CircleGeometry.projChart x ∈ B)) ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBm, hBfix⟩
      obtain ⟨_, f₀, hf₀1, hBf₀⟩ := mem_alltopBlocks.mp hBm
      have hf₀_inf : f₀ • CircleGeometry.projInfty F = CircleGeometry.projInfty F :=
        hBfix ▸ hfixPt_spec hBm f₀ hf₀1 hBf₀
      obtain ⟨c, hc0, a₁, a₂, h12, h12c, hBeq⟩ :=
        (alltopBlocks_fixing_projInfty_iff hF hm).mp ⟨hBm, f₀, hf₀1, hBf₀, hf₀_inf⟩
      have hfilter_eq : (Finset.univ : Finset F).filter (fun x ↦ CircleGeometry.projChart x ∈ B) =
          {a₁, a₁ + c, a₂, a₂ + c} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBeq,
          Finset.mem_insert, Finset.mem_singleton, CircleGeometry.projChart_inj,
          CircleGeometry.projChart_ne_projInfty, or_false]
      obtain ⟨_, hcard4, hsum4⟩ := alltopC_four_distinct_and_sum_zero hc0 h12 h12c
      rw [hfilter_eq]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard4⟩, hsum4⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      have hInf_mem {B : Finset (ℙ F (Fin 2 → F))} (hB : B ∈ fib (CircleGeometry.projInfty F)) :
          CircleGeometry.projInfty F ∈ B := by
        rcases Finset.mem_filter.mp hB with ⟨hBm, hBfix⟩
        obtain ⟨_, f₀, hf₀1, hBf₀⟩ := mem_alltopBlocks.mp hBm
        have hf₀_inf := hBfix ▸ hfixPt_spec hBm f₀ hf₀1 hBf₀
        obtain ⟨c, _, a₁, a₂, _, _, hBeq⟩ :=
          (alltopBlocks_fixing_projInfty_iff hF hm).mp ⟨hBm, f₀, hf₀1, hBf₀, hf₀_inf⟩
        rw [hBeq]; simp
      ext p
      rcases alltopC_eq_projInfty_or_exists_projChart p with rfl | ⟨x, rfl⟩
      · simp [hInf_mem hB₁, hInf_mem hB₂]
      · have := Finset.ext_iff.mp heq x
        simpa using this
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hSsum⟩
      have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hSp).2
      have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₁, ha₁⟩ := hne1
      have hS3 : (S.erase a₁).card = 3 := by rw [Finset.card_erase_of_mem ha₁, hS4]
      obtain ⟨b₁, a₂, b₂, hb₁a₂, hb₁b₂, ha₂b₂, hSer⟩ := Finset.card_eq_three.mp hS3
      have ha₁b₁ : a₁ ≠ b₁ := (Finset.ne_of_mem_erase (hSer ▸ Finset.mem_insert_self b₁ _)).symm
      have ha₁a₂ : a₁ ≠ a₂ := (Finset.ne_of_mem_erase (hSer ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_self a₂ _))).symm
      have ha₁b₂ : a₁ ≠ b₂ := (Finset.ne_of_mem_erase (hSer ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)))).symm
      have hS_eq : S = {a₁, b₁, a₂, b₂} := by rw [← Finset.insert_erase ha₁, hSer]
      let c : F := a₁ + b₁
      have hc0 : c ≠ 0 := fun h0 ↦ ha₁b₁ (CharTwo.add_eq_zero.mp h0)
      have hb₁_eq : b₁ = a₁ + c := by
        dsimp only [c]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      have hb₂_eq : b₂ = a₂ + c := by
        rw [hS_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          at hSsum
        · have h0 : b₂ + (a₂ + c) = 0 := by
            calc b₂ + (a₂ + c) = a₁ + (b₁ + (a₂ + b₂)) := by dsimp only [c]; ring
              _ = 0 := hSsum
          exact CharTwo.add_eq_zero.mp h0
        · simp [ha₂b₂]
        · simp [hb₁a₂, hb₁b₂]
        · simp [ha₁b₁, ha₁a₂, ha₁b₂]
      have h12c : a₁ ≠ a₂ + c := hb₂_eq ▸ ha₁b₂
      let B : Finset (ℙ F (Fin 2 → F)) :=
        {CircleGeometry.projChart a₁, CircleGeometry.projChart (a₁ + c),
         CircleGeometry.projChart a₂, CircleGeometry.projChart (a₂ + c),
         CircleGeometry.projInfty F}
      obtain ⟨hBm, f, hf1, hBf, hf_inf⟩ :=
        (alltopBlocks_fixing_projInfty_iff hF hm).mpr ⟨c, hc0, a₁, a₂, ha₁a₂, h12c, rfl⟩
      have hBfix : fixPt B = CircleGeometry.projInfty F := by
        have hspec := hfixPt_spec hBm f hf1 hBf
        obtain ⟨_, _, _, huniq⟩ := pgl_orderOf_and_fixedPoint_of_card_five_fixed hF hm
          (mem_alltopBlocks.mp hBm).1 hf1 hBf
        exact (huniq _ hspec).trans (huniq _ hf_inf).symm
      refine ⟨B, Finset.mem_filter.mpr ⟨hBm, hBfix⟩, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, hS_eq, hb₁_eq, hb₂_eq,
        Finset.mem_insert, Finset.mem_singleton, CircleGeometry.projChart_inj,
        CircleGeometry.projChart_ne_projInfty, or_false]
  have h4_mul_zeroSum4 : 4 * zeroSum4.card = (Fintype.card F).choose 3 := by
    have hT_ext (T : Finset F) (hT : T ∈ Finset.univ.powersetCard 3) :
        (∑ x ∈ T, x) ∉ T ∧ insert (∑ x ∈ T, x) T ∈ zeroSum4 := by
      have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT3
      have hsum_eq : ∑ a ∈ ({x, y, z} : Finset F), a = x + y + z := by
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · simp [hyz]
        · simp [hxy, hxz]
      have hnotMem : x + y + z ∉ ({x, y, z} : Finset F) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h ↦ hyz ?_, fun h ↦ hxz ?_, fun h ↦ hxy ?_⟩
        · have := congrArg (x + ·) h
          rw [← add_assoc, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
          exact CharTwo.add_eq_zero.mp this
        · have h0 : x + z = 0 := by
            calc x + z = (y + y) + (x + z) := by rw [CharTwo.add_self_eq_zero, zero_add]
              _ = y + (x + y + z) := by ring
              _ = y + y := by rw [h]
              _ = 0 := CharTwo.add_self_eq_zero y
          exact CharTwo.add_eq_zero.mp h0
        · have := congrArg (· + z) h
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
          exact CharTwo.add_eq_zero.mp this
      rw [hsum_eq]
      refine ⟨hnotMem, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩⟩
      · rw [Finset.card_insert_of_notMem hnotMem, Finset.card_insert_of_notMem (by simp [hxy, hxz]),
          Finset.card_pair hyz]
      · rw [Finset.sum_insert hnotMem, hsum_eq, CharTwo.add_self_eq_zero]
    have hcard_eq : (Finset.univ.powersetCard 3 : Finset (Finset F)).card =
        ∑ S ∈ zeroSum4, (S.powersetCard 3).card := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := fun T : Finset F ↦ insert (∑ x ∈ T, x) T)
        (s := (Finset.univ : Finset F).powersetCard 3) (t := zeroSum4)
        (fun T hT ↦ (hT_ext T hT).2)
      rw [hpart]
      refine Finset.sum_congr rfl fun S hS ↦ congrArg Finset.card ?_
      rcases Finset.mem_filter.mp hS with ⟨hSp, hSsum⟩
      have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hSp).2
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hT3, rfl⟩
        exact ⟨Finset.subset_insert _ _, hT3⟩
      · rintro ⟨hTS, hT3⟩
        refine ⟨hT3, ?_⟩
        have hdiff_card : (S \ T).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, hS4, hT3]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff_card
        have hw_sum : w + ∑ x ∈ T, x = 0 := by
          have hunion : S = (S \ T) ∪ T := (Finset.sdiff_union_of_subset hTS).symm
          have hdisj : Disjoint (S \ T) T := Finset.sdiff_disjoint
          have hs := congrArg (fun A : Finset F ↦ ∑ x ∈ A, x) hunion
          rw [hSsum, Finset.sum_union hdisj, hw, Finset.sum_singleton] at hs
          exact hs.symm
        have hw_eq : ∑ x ∈ T, x = w := (CharTwo.add_eq_zero.mp hw_sum).symm
        rw [hw_eq, ← Finset.singleton_union, ← hw, Finset.sdiff_union_of_subset hTS]
    have hsum4 : ∑ S ∈ zeroSum4, (S.powersetCard 3).card = 4 * zeroSum4.card := by
      have h4 : ∀ S ∈ zeroSum4, (S.powersetCard 3).card = 4 := fun S hS ↦ by
        rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]
        decide
      rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.card_powersetCard, Finset.card_univ] at hcard_eq
    exact hsum4.symm.trans hcard_eq.symm
  have hP1 : Fintype.card (ℙ F (Fin 2 → F)) = Fintype.card F + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F),
      Nat.card_eq_fintype_card]
  have hchoose : (Fintype.card F + 1) * (Fintype.card F).choose 3 =
      4 * (Fintype.card F + 1).choose 4 := by
    have := Nat.add_one_mul_choose_eq (Fintype.card F) 3
    linarith
  have hmul4 : 4 * (alltopBlocks F).card = 4 * (Fintype.card F + 1).choose 4 := by
    calc 4 * (alltopBlocks F).card
      _ = (Fintype.card F + 1) * (4 * zeroSum4.card) := by
          rw [htotal, hP1, hfib_inf_eq_zeroSum4]; ring
      _ = (Fintype.card F + 1) * (Fintype.card F).choose 3 := by rw [h4_mul_zeroSum4]
      _ = 4 * (Fintype.card F + 1).choose 4 := hchoose
  omega

end AlltopFamilyAndCount

end Papers.arxiv_2106_10903
