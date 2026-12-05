module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luca Notarnicola, Gabor Wiese, "The Hidden Lattice Problem", arXiv:2111.05436 (v1),
https://arxiv.org/abs/2111.05436. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.GeometryOfNumbers.BanaszczykTransference
public import Papers.arxiv_2111_05436.OrthogonalCompletion

import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Orthogonal and Congruence Algorithms for the Hidden Lattice Problem and Transference

Section 3 of Notarnicola and Wiese, *The Hidden Lattice Problem* (`arXiv:2111.05436v1`): modular
coordinate maps, Algorithm I (Algorithm 1, Eq. (2), Proposition 6 and its arbitrary-basis
counterexample), sublattice `Q` (Eq. (3), Lemma 7), Algorithm II (Algorithm 2, Lemma 8,
Proposition 9), and Banaszczyk transference (Theorem 10, Proposition 11).

## Main declarations

* `Papers.arxiv_2111_05436.IsModNClean`, `Papers.arxiv_2111_05436.coordEquiv`,
  `Papers.arxiv_2111_05436.coordModN`, `Papers.arxiv_2111_05436.modImage`,
  `Papers.arxiv_2111_05436.isModNClean_of_linearIndependent_zmod`.
* `Papers.arxiv_2111_05436.phiHom`, `Papers.arxiv_2111_05436.algoISublattice`,
  `Papers.arxiv_2111_05436.norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice_basis`,
  `Papers.arxiv_2111_05436.norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice`,
  `Papers.arxiv_2111_05436.counterexample_prop_size_algo1_arbitrary_basis`,
  `Papers.arxiv_2111_05436.orthoLattice_algoISublattice_eq_completion`,
  `Papers.arxiv_2111_05436.isHLPSolution_of_algoISublattice`.
* `Papers.arxiv_2111_05436.sublatticeQ`, `Papers.arxiv_2111_05436.sublatticeQ_eq_inf`,
  `Papers.arxiv_2111_05436.index_sublatticeQ_dvd`,
  `Papers.arxiv_2111_05436.index_sublatticeQ_eq`,
  `Papers.arxiv_2111_05436.norm_ge_sublatticeVolume_div_prod_norm_mul_prod_successiveMin`,
  `Papers.arxiv_2111_05436.norm_ge_of_mem_congruenceLattice_sdiff_ratSpan`,
  `Papers.arxiv_2111_05436.algoIISublattice`,
  `Papers.arxiv_2111_05436.completion_algoIISublattice_eq_completion`,
  `Papers.arxiv_2111_05436.isHLPSolution_of_algoIISublattice`.
* `Papers.arxiv_2111_05436.transference_euclidean`,
  `Papers.arxiv_2111_05436.transference_orthoLatticeModN_congruenceLattice`,
  `Papers.arxiv_2111_05436.prod_sublatticeSuccessiveMin_orthoLatticeModN_le`,
  `Papers.arxiv_2111_05436.prod_sublatticeSuccessiveMin_congruenceLattice_le`.

## Source correspondence

Source file: `hidden_lattice.tex` (`arXiv:2111.05436v1`):
Section 3, Algorithm 1, Eq. (2), Proposition 6, Algorithm 2, Eq. (3), Lemma 7, Lemma 8,
Proposition 9, Theorem 10, and Proposition 11.

## Formalization notes

* Proposition 6 (`arXiv:2111.05436v1`, Sec. 3.1): The statement quantifies over any
  `ℤ`-basis `B` of a `μ`-small complete lattice `L`, while the proof uses `σ(B) ≤ μ`, which holds
  for a `μ`-small witness basis rather than every basis `B` of `L`. We prove both the exact
  basis-size bound with `σ(B)` and the `μ`-bound when `σ(B) ≤ μ`, and construct a counterexample
  `counterexample_prop_size_algo1_arbitrary_basis` at `m = 3, n = 2, r = 1, N = 101, μ = 1`.
-/

public section

open Finset Function MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2111_05436

/-! ### Modular cleanliness and coordinate homomorphisms -/

/-- Modular cleanliness of `L ⊆ ℤ^m` modulo `N`: `L ≤ ℤ^m` and `L ∩ N ℤ^m ≤ N L`, ensuring that
reduction of `L`-coordinates modulo `|N|` extends uniquely to `congruenceLattice N L = L + N ℤ^m`.
-/
def IsModNClean {m : ℕ} (N : ℤ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Prop :=
  L ≤ ZLattice.stdEuclideanLattice m ∧
    L ⊓ (N : ℝ) • ZLattice.stdEuclideanLattice m ≤ (N : ℝ) • L

lemma isModNClean_def {m : ℕ} (N : ℤ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsModNClean N L = (L ≤ ZLattice.stdEuclideanLattice m ∧
      L ⊓ (N : ℝ) • ZLattice.stdEuclideanLattice m ≤ (N : ℝ) • L) := by rfl

@[simp, grind =]
lemma isModNClean_iff {m : ℕ} {N : ℤ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    IsModNClean N L ↔ L ≤ ZLattice.stdEuclideanLattice m ∧
      L ⊓ (N : ℝ) • ZLattice.stdEuclideanLattice m ≤ (N : ℝ) • L := by rfl

lemma IsModNClean.le_stdEuclideanLattice {m : ℕ} {N : ℤ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (h : IsModNClean N L) :
    L ≤ ZLattice.stdEuclideanLattice m := (isModNClean_iff.mp h).1

lemma IsModNClean.inf_smul_le {m : ℕ} {N : ℤ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (h : IsModNClean N L) :
    L ⊓ (N : ℝ) • ZLattice.stdEuclideanLattice m ≤ (N : ℝ) • L := (isModNClean_iff.mp h).2

/-- Every complete integer lattice `L` (`\overline{L} = L`) satisfies `IsModNClean N L`. -/
theorem IsCompleteIntLattice.isModNClean {m : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : IsCompleteIntLattice L) (N : ℤ) :
    IsModNClean N L :=
  isModNClean_iff.mpr ⟨hL.le_stdEuclideanLattice,
    (smul_eq_inf_smul_stdEuclideanLattice_of_isCompleteIntLattice hL N).ge⟩

private lemma linearIndependent_int_of_zmod {m n k : ℕ} (hk : 2 ≤ k) {v : Fin n → Fin m → ℤ}
    (hli : LinearIndependent (ZMod k) (fun i ↦ intPiMod k m (v i))) : LinearIndependent ℤ v := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  suffices ∀ s : ℕ, ∀ g : Fin n → ℤ, (∑ i, (g i).natAbs) = s →
      ∑ i, g i • v i = 0 → ∀ i, g i = 0 from fun g hg ↦ this _ g rfl hg
  intro s; induction s using Nat.strong_induction_on with | ind s ih =>
  intro g hs hg
  have hmod : ∑ i : Fin n, (g i : ZMod k) • intPiMod k m (v i) = 0 := by
    ext j; have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    simpa [intPiMod_apply] using show ((∑ i : Fin n, g i * v i j : ℤ) : ZMod k) = 0 by
      rw [hj, Int.cast_zero]
  choose q hq using fun i ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd (g i) k).mp (hli (fun j ↦ (g j : ZMod k)) hmod i)
  by_cases hs0 : s = 0
  · exact fun i ↦ Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (hs.trans hs0).le))
  · have hq0 : ∑ i : Fin n, q i • v i = 0 := by
      ext j; have hj := congrFun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      have hmul : (k : ℤ) * ∑ i : Fin n, q i * v i j = 0 := by
        rw [Finset.mul_sum]; convert hj using 2 with i; rw [hq i, mul_assoc]
      exact (mul_eq_zero.mp hmul).resolve_left (by omega)
    have hmul_abs : s = k * ∑ i : Fin n, (q i).natAbs := by
      rw [← hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hq i, Int.natAbs_mul, Int.natAbs_natCast]
    have hq_lt : ∑ i : Fin n, (q i).natAbs < s := by
      rcases Nat.eq_zero_or_pos (∑ i : Fin n, (q i).natAbs) with h0 | hp
      · exfalso; rw [h0, mul_zero] at hmul_abs; exact hs0 hmul_abs
      · nlinarith
    exact fun i ↦ by rw [hq i, ih _ hq_lt q rfl hq0 i, mul_zero]

/-- If `v : Fin n → Fin m → ℤ` is linearly independent modulo `k ≥ 2`, then `v` is `ℤ`-linearly
independent, `L = span_ℤ {intToEuclid (v i)}` has `ℤ`-rank `n`, and `IsModNClean (k : ℤ) L` holds.
-/
theorem isModNClean_of_linearIndependent_zmod {m n k : ℕ} (hk : 2 ≤ k) {v : Fin n → Fin m → ℤ}
    (hli : LinearIndependent (ZMod k) (fun i ↦ intPiMod k m (v i))) :
    LinearIndependent ℤ v ∧
      Module.finrank ℤ (Submodule.span ℤ (Set.range (intToEuclid ∘ v))) = n ∧
      IsModNClean (k : ℤ) (Submodule.span ℤ (Set.range (intToEuclid ∘ v))) := by
  have hv_li : LinearIndependent ℤ v := linearIndependent_int_of_zmod hk hli
  let ιE : (Fin m → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin m) :=
    (ZLattice.stdEuclideanLattice m).subtype.comp (intToEuclidLinearEquiv m).toLinearMap
  have hvE_li : LinearIndependent ℤ (intToEuclid ∘ v) := by
    rw [show intToEuclid ∘ v = ιE ∘ v by ext i j; simp [ιE]]
    exact hv_li.map' ιE (LinearMap.ker_eq_bot.mpr
      (Subtype.val_injective.comp (intToEuclidLinearEquiv m).injective))
  set L := Submodule.span ℤ (Set.range (intToEuclid ∘ v))
  let B : Module.Basis (Fin n) ℤ L := Module.Basis.span hvE_li
  refine ⟨hv_li, by rw [Module.finrank_eq_card_basis B, Fintype.card_fin], isModNClean_iff.mpr
    ⟨Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact intToEuclid_mem_stdEuclideanLattice (v i)),
     ?_⟩⟩
  rintro x ⟨hxL, hxk⟩
  let c : Fin n → ℤ := B.equivFun ⟨x, hxL⟩
  have hx_sum : x = intToEuclid (∑ i : Fin n, c i • v i) := by
    have hrepr := congrArg Subtype.val (B.sum_equivFun ⟨x, hxL⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
    rw [← hrepr, intToEuclid_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [intToEuclid_zsmul]; congr 1
      exact congrArg Subtype.val (Module.Basis.span_apply hvE_li i)
  have hmod0 : ∑ i : Fin n, (c i : ZMod k) • intPiMod k m (v i) = 0 := by
    ext j; obtain ⟨q, hq⟩ := mem_intCast_smul_stdEuclideanLattice_iff.mp hxk j
    have hxj : (∑ i : Fin n, c i * v i j : ℤ) = (k : ℤ) * q := Int.cast_injective (α := ℝ) <| by
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w j) hx_sum
      simp only [intToEuclid_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm.trans hq
    simpa [intPiMod_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mpr ⟨q, hxj⟩
  choose d hd using fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) k).mp
    ((Fintype.linearIndependent_iff.mp hli) (fun j ↦ (c j : ZMod k)) hmod0 i)
  refine (Submodule.mem_smul_pointwise_iff_exists x ((k : ℤ) : ℝ) L).mpr
    ⟨∑ i : Fin n, d i • intToEuclid (v i),
      Submodule.sum_mem L fun i _ ↦ L.smul_mem (d i) (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  rw [hx_sum, show ∑ i : Fin n, d i • intToEuclid (v i) = intToEuclid (∑ i : Fin n, d i • v i) by
    simp only [intToEuclid_sum, intToEuclid_zsmul], intToEuclid_smul_real]
  congr 1; ext j
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i, mul_assoc]

section CoordMaps

variable {m n : ℕ} {N : ℤ} {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))}

/-- Coordinate isomorphism `c_B : L ≃ₗ[ℤ] ℤ^n` associated to a `ℤ`-basis `B` of `L`. -/
noncomputable def coordEquiv (B : Module.Basis (Fin n) ℤ L) :
    L ≃ₗ[ℤ] ZLattice.stdEuclideanLattice n := B.equivFun.trans (intToEuclidLinearEquiv n)

lemma coordEquiv_def (B : Module.Basis (Fin n) ℤ L) :
    coordEquiv B = B.equivFun.trans (intToEuclidLinearEquiv n) := by rfl

@[simp, grind =] lemma coe_coordEquiv_apply (B : Module.Basis (Fin n) ℤ L) (x : L) :
    ((coordEquiv B x : ZLattice.stdEuclideanLattice n) : EuclideanSpace ℝ (Fin n)) =
      intToEuclid (B.equivFun x) := by
  rw [coordEquiv_def, LinearEquiv.trans_apply, coe_intToEuclidLinearEquiv_apply]

@[simp] lemma intToEuclidLinearEquiv_symm_coordEquiv (B : Module.Basis (Fin n) ℤ L) (x : L) :
    (intToEuclidLinearEquiv n).symm (coordEquiv B x) = B.equivFun x := by
  rw [coordEquiv_def, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

@[simp, grind =] lemma coordEquiv_symm_apply (B : Module.Basis (Fin n) ℤ L)
    (v : ZLattice.stdEuclideanLattice n) :
    (coordEquiv B).symm v = B.equivFun.symm ((intToEuclidLinearEquiv n).symm v) := by
  rw [coordEquiv_def, LinearEquiv.symm_trans_apply]

private lemma piMod_coordEquiv_eq_of_sub_mem (hclean : IsModNClean N L)
    (B : Module.Basis (Fin n) ℤ L) {l₁ l₂ : EuclideanSpace ℝ (Fin m)}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hsub : l₁ - l₂ ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m) :
    piMod N.natAbs n (coordEquiv B ⟨l₁, hl₁⟩) = piMod N.natAbs n (coordEquiv B ⟨l₂, hl₂⟩) := by
  obtain ⟨u, huL, huEq⟩ := (Submodule.mem_smul_pointwise_iff_exists (l₁ - l₂) (N : ℝ) L).mp
    (hclean.inf_smul_le ⟨L.sub_mem hl₁ hl₂, hsub⟩)
  have hsub_st : (⟨l₁, hl₁⟩ : L) - ⟨l₂, hl₂⟩ = N • ⟨u, huL⟩ := Subtype.ext <| by
    change l₁ - l₂ = N • u; rw [← Int.cast_smul_eq_zsmul ℝ N u]; exact huEq.symm
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hsub_st, map_smul, map_smul]; ext i
  simp [zsmul_eq_mul,
    (ZMod.intCast_zmod_eq_zero_iff_dvd N N.natAbs).mpr (Int.natAbs_dvd.mpr dvd_rfl)]

private lemma coordModN_aux (hclean : IsModNClean N L) (B : Module.Basis (Fin n) ℤ L)
    (x : congruenceLattice N L) {l : EuclideanSpace ℝ (Fin m)} (hl : l ∈ L)
    (hsub : (x : EuclideanSpace ℝ (Fin m)) - l ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m) :
    piMod N.natAbs n (coordEquiv B ⟨(memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose,
      (memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose_spec.1⟩) =
      piMod N.natAbs n (coordEquiv B ⟨l, hl⟩) := by
  set w := (memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose
  have hw := (memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose_spec
  exact piMod_coordEquiv_eq_of_sub_mem hclean B hw.1 hl
    ((show w - l = (x.1 - l) - (x.1 - w) by abel) ▸ Submodule.sub_mem _ hsub hw.2)

/-- Canonical modular coordinate homomorphism `c_{B, N} : L_N →ₗ[ℤ] (ℤ/|N|ℤ)^n` extending
`π_{|N|} ∘ c_B` from `L` to `congruenceLattice N L` when `IsModNClean N L`. -/
noncomputable def coordModN (hclean : IsModNClean N L) (B : Module.Basis (Fin n) ℤ L) :
    congruenceLattice N L →ₗ[ℤ] (Fin n → ZMod N.natAbs) where
  toFun x :=
    let hmod := (mem_congruenceLattice_iff.mp x.2).2
    piMod N.natAbs n (coordEquiv B ⟨(memModN_iff.mp hmod).choose,
      (memModN_iff.mp hmod).choose_spec.1⟩)
  map_add' x y := by
    dsimp only
    set wx := (memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose
    have hwx := (memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose_spec
    set wy := (memModN_iff.mp (mem_congruenceLattice_iff.mp y.2).2).choose
    have hwy := (memModN_iff.mp (mem_congruenceLattice_iff.mp y.2).2).choose_spec
    rw [coordModN_aux hclean B (x + y) (L.add_mem hwx.1 hwy.1)
      ((show (x + y).1 - (wx + wy) = (x.1 - wx) + (y.1 - wy) by
        change (x.1 + y.1) - (wx + wy) = _; abel) ▸ Submodule.add_mem _ hwx.2 hwy.2)]
    change piMod N.natAbs n (coordEquiv B (⟨wx, hwx.1⟩ + ⟨wy, hwy.1⟩)) = _
    rw [map_add, map_add]
  map_smul' c x := by
    dsimp only [RingHom.id_apply]
    set wx := (memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose
    have hwx := (memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose_spec
    rw [coordModN_aux hclean B (c • x) (L.smul_mem c hwx.1)
      ((show (c • x).1 - c • wx = c • (x.1 - wx) by
        change c • x.1 - c • wx = _; rw [smul_sub]) ▸ Submodule.smul_mem _ c hwx.2)]
    change piMod N.natAbs n (coordEquiv B (c • ⟨wx, hwx.1⟩)) = _
    rw [map_smul, map_smul]

lemma coordModN_def (hclean : IsModNClean N L) (B : Module.Basis (Fin n) ℤ L)
    (x : congruenceLattice N L) :
    coordModN hclean B x = piMod N.natAbs n (coordEquiv B
      ⟨(memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose,
        (memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2).choose_spec.1⟩) := by rfl

/-- If `(x : ℝ^m) - l ∈ N ℤ^m` with `l ∈ L`, then `coordModN hclean B x = π_{|N|}(c_B(l))`. -/
theorem coordModN_eq_of_sub_mem (hclean : IsModNClean N L) (B : Module.Basis (Fin n) ℤ L)
    (x : congruenceLattice N L) {l : EuclideanSpace ℝ (Fin m)} (hl : l ∈ L)
    (hsub : (x : EuclideanSpace ℝ (Fin m)) - l ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m) :
    coordModN hclean B x = piMod N.natAbs n (coordEquiv B ⟨l, hl⟩) :=
  coordModN_aux hclean B x hl hsub

@[simp, grind =]
theorem coordModN_of_mem (hclean : IsModNClean N L) (B : Module.Basis (Fin n) ℤ L)
    {l : EuclideanSpace ℝ (Fin m)} (hl : l ∈ L) :
    coordModN hclean B ⟨l, le_congruenceLattice N hclean.le_stdEuclideanLattice hl⟩ =
      piMod N.natAbs n (coordEquiv B ⟨l, hl⟩) := coordModN_eq_of_sub_mem hclean B _ hl (by simp)

@[simp]
theorem coordModN_add_smul (hclean : IsModNClean N L) (B : Module.Basis (Fin n) ℤ L)
    {l t : EuclideanSpace ℝ (Fin m)} (hl : l ∈ L) (ht : t ∈ ZLattice.stdEuclideanLattice m) :
    coordModN hclean B ⟨l + (N : ℝ) • t, Submodule.add_mem _
      (le_congruenceLattice N hclean.le_stdEuclideanLattice hl)
      (smul_stdEuclideanLattice_le_congruenceLattice N L
        (Submodule.smul_mem_pointwise_smul t (N : ℝ) _ ht))⟩ =
      piMod N.natAbs n (coordEquiv B ⟨l, hl⟩) :=
  coordModN_eq_of_sub_mem hclean B _ hl
    (by simpa using Submodule.smul_mem_pointwise_smul t (N : ℝ) _ ht)

@[simp]
theorem coordModN_eq_zero_of_mem_smul_stdEuclideanLattice (hclean : IsModNClean N L)
    (B : Module.Basis (Fin n) ℤ L) {v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m) :
    coordModN hclean B ⟨v, smul_stdEuclideanLattice_le_congruenceLattice N L hv⟩ = 0 := by
  have h := coordModN_eq_of_sub_mem hclean B
    ⟨v, smul_stdEuclideanLattice_le_congruenceLattice N L hv⟩ L.zero_mem (by simpa using hv)
  change _ = piMod N.natAbs n (coordEquiv B 0) at h; rw [h, map_zero, map_zero]

/-- Exact kernel characterization: `x ∈ ker(c_{B, N})` iff `(x : ℝ^m) ∈ N ℤ^m`. -/
theorem mem_ker_coordModN_iff (hclean : IsModNClean N L) (B : Module.Basis (Fin n) ℤ L)
    {x : congruenceLattice N L} :
    x ∈ LinearMap.ker (coordModN hclean B) ↔
      (x : EuclideanSpace ℝ (Fin m)) ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hx0 ↦ ?_, coordModN_eq_zero_of_mem_smul_stdEuclideanLattice hclean B⟩
  obtain ⟨w, hwL, hxw⟩ := memModN_iff.mp (mem_congruenceLattice_iff.mp x.2).2
  rw [coordModN_eq_of_sub_mem hclean B x hwL hxw] at hx0
  obtain ⟨z, hz, hwz⟩ := (Submodule.mem_smul_pointwise_iff_exists _
    ((N.natAbs : ℤ) : ℝ) (ZLattice.stdEuclideanLattice n)).mp (mem_ker_piMod_iff.mp hx0)
  let u := (coordEquiv B).symm ⟨z, hz⟩
  have hu_eq : ((N.natAbs : ℤ) • u : L) = ⟨w, hwL⟩ := (coordEquiv B).injective <| Subtype.ext <| by
    rw [map_smul, LinearEquiv.apply_symm_apply]
    change (N.natAbs : ℤ) • z = (coordEquiv B ⟨w, hwL⟩).1
    rw [← Int.cast_smul_eq_zsmul ℝ (N.natAbs : ℤ) z, hwz]
  have hw_eq : w = ((N.natAbs : ℤ) : ℝ) • u.1 := by
    rw [Int.cast_smul_eq_zsmul]; exact (congrArg Subtype.val hu_eq).symm
  have hsmul_eq : ((N.natAbs : ℤ) : ℝ) • ZLattice.stdEuclideanLattice m =
      (N : ℝ) • ZLattice.stdEuclideanLattice m := by
    rcases Int.natAbs_eq N with h | h
    · rw [← h]
    · conv_rhs => rw [h]
      rw [Int.cast_neg, neg_smul_submodule]
  have hwN : w ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m := hsmul_eq ▸ hw_eq ▸
    Submodule.smul_mem_pointwise_smul u.1 ((N.natAbs : ℤ) : ℝ) _ (hclean.le_stdEuclideanLattice u.2)
  exact (show (x : EuclideanSpace ℝ (Fin m)) = (x.1 - w) + w by abel) ▸ Submodule.add_mem _ hxw hwN

/-- Modular image `M_B = c_{B, N}(M) ≤ (ℤ/|N|ℤ)^n` for `M ≤ ℤ^m` with `M ⊆ L (mod N)`. -/
noncomputable def modImage (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) :
    Submodule ℤ (Fin n → ZMod N.natAbs) :=
  LinearMap.range ((coordModN hclean B).comp
    (Submodule.inclusion ((sublatticeModN_iff_le_congruenceLattice hM).mp hML)))

lemma modImage_def (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) :
    modImage hclean hM hML B = LinearMap.range ((coordModN hclean B).comp
      (Submodule.inclusion ((sublatticeModN_iff_le_congruenceLattice hM).mp hML))) := by rfl

@[simp, grind =]
lemma mem_modImage_iff (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) {a : Fin n → ZMod N.natAbs} :
    a ∈ modImage hclean hM hML B ↔ ∃ x : EuclideanSpace ℝ (Fin m), ∃ hxM : x ∈ M,
      coordModN hclean B ⟨x, (sublatticeModN_iff_le_congruenceLattice hM).mp hML hxM⟩ = a := by
  rw [modImage_def, LinearMap.mem_range]
  exact ⟨fun ⟨⟨x, hxM⟩, h⟩ ↦ ⟨x, hxM, h⟩, fun ⟨x, hxM, h⟩ ↦ ⟨⟨x, hxM⟩, h⟩⟩

/-- `modImage` agrees with the image of all of `congruenceLattice N M` under `coordModN`. -/
theorem modImage_eq_map_congruenceLattice (hclean : IsModNClean N L)
    (hM : M ≤ ZLattice.stdEuclideanLattice m) (hML : SublatticeModN N M L)
    (B : Module.Basis (Fin n) ℤ L) :
    modImage hclean hM hML B =
      ((congruenceLattice N M).submoduleOf (congruenceLattice N L)).map (coordModN hclean B) := by
  ext a; rw [mem_modImage_iff, Submodule.mem_map]
  refine ⟨fun ⟨x, hxM, h⟩ ↦ ⟨⟨x, (sublatticeModN_iff_le_congruenceLattice hM).mp hML hxM⟩,
    le_congruenceLattice N hM hxM, h⟩, fun ⟨⟨y, hyL⟩, hyMN, h⟩ ↦ ?_⟩
  obtain ⟨x, hxM, hyx⟩ := memModN_iff.mp (mem_congruenceLattice_iff.mp hyMN).2
  have hker := (mem_ker_coordModN_iff hclean B (x := ⟨y, hyL⟩ -
    ⟨x, (sublatticeModN_iff_le_congruenceLattice hM).mp hML hxM⟩)).mpr hyx
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker; exact ⟨x, hxM, hker.symm.trans h⟩
end CoordMaps

instance instDiscreteTopologyModSubgroupCongruenceLattice {n k : ℕ}
    (S : Submodule ℤ (Fin n → ZMod k)) : DiscreteTopology (modSubgroupCongruenceLattice k S) :=
  discreteTopology_of_le_stdEuclideanLattice
    (modSubgroupCongruenceLattice_le_stdEuclideanLattice k S)

lemma modSubgroupOrthoLattice_le_stdEuclideanLattice {n k : ℕ} (S : Submodule ℤ (Fin n → ZMod k)) :
    modSubgroupOrthoLattice k S ≤ ZLattice.stdEuclideanLattice n := by
  rw [modSubgroupOrthoLattice_def]; exact orthoLatticeModN_le_stdEuclideanLattice _ _

instance instDiscreteTopologyModSubgroupOrthoLattice {n k : ℕ}
    (S : Submodule ℤ (Fin n → ZMod k)) : DiscreteTopology (modSubgroupOrthoLattice k S) :=
  discreteTopology_of_le_stdEuclideanLattice (modSubgroupOrthoLattice_le_stdEuclideanLattice S)

lemma finrank_modSubgroupCongruenceLattice {n k : ℕ} (hk : k ≠ 0)
    (S : Submodule ℤ (Fin n → ZMod k)) : Module.finrank ℤ (modSubgroupCongruenceLattice k S) = n :=
  congruenceLattice_modSubgroupCongruenceLattice k S ▸
    finrank_congruenceLattice (Nat.cast_ne_zero.mpr hk) _

lemma finrank_modSubgroupOrthoLattice {n k : ℕ} (hk : k ≠ 0) (S : Submodule ℤ (Fin n → ZMod k)) :
    Module.finrank ℤ (modSubgroupOrthoLattice k S) = n := by
  rw [modSubgroupOrthoLattice_def]; exact finrank_orthoLatticeModN (Nat.cast_ne_zero.mpr hk) _

/-! ### Homomorphism `Φ_B`, size lower bound, counterexample, and Algorithm I -/

section AlgoI

variable {m n : ℕ} {N : ℤ} {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))}

private lemma floor_inner_basis_cast (hclean : IsModNClean N L) (B : Module.Basis (Fin n) ℤ L)
    (u : orthoLatticeModN N M) (i : Fin n) :
    (⌊⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫⌋ : ℝ) =
      ⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫ := by
  obtain ⟨k, hk⟩ := exists_int_inner_of_mem_stdEuclideanLattice
    (orthoLatticeModN_le_stdEuclideanLattice N M u.2) (hclean.le_stdEuclideanLattice (B i).2)
  simp [hk]

private lemma phiVec_mem_modSubgroupOrthoLattice (hclean : IsModNClean N L)
    (hM : M ≤ ZLattice.stdEuclideanLattice m) (hML : SublatticeModN N M L)
    (B : Module.Basis (Fin n) ℤ L) (u : orthoLatticeModN N M) :
    intToEuclid (fun i : Fin n ↦
      ⌊⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫⌋) ∈
      modSubgroupOrthoLattice N.natAbs (modImage hclean hM hML B) := by
  set z : Fin n → ℤ := fun i ↦
    ⌊⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫⌋
  refine mem_modSubgroupOrthoLattice_iff.mpr ⟨intToEuclid_mem_stdEuclideanLattice z, fun a ha ↦ ?_⟩
  obtain ⟨x, hxM, rfl⟩ := (mem_modImage_iff hclean hM hML B).mp ha
  have hxL := (sublatticeModN_iff_le_congruenceLattice hM).mp hML hxM
  obtain ⟨l, hlL, hxl⟩ := memModN_iff.mp (mem_congruenceLattice_iff.mp hxL).2
  rw [coordModN_eq_of_sub_mem hclean B ⟨x, hxL⟩ hlL hxl]
  let c : Fin n → ℤ := B.equivFun ⟨l, hlL⟩
  have hpi_l : piMod N.natAbs n (coordEquiv B ⟨l, hlL⟩) = intPiMod N.natAbs n c := by
    ext i; rw [piMod_apply, intToEuclidLinearEquiv_symm_coordEquiv, intPiMod_apply]
  rw [piMod_intToEuclid, hpi_l, show (intPiMod N.natAbs n z ⬝ᵥ intPiMod N.natAbs n c :
    ZMod N.natAbs) = ((z ⬝ᵥ c : ℤ) : ZMod N.natAbs) by simp [dotProduct, intPiMod_apply]]
  have hl_sum : l = ∑ i : Fin n, (c i : ℝ) • (B i : EuclideanSpace ℝ (Fin m)) := by
    simpa only [Submodule.coe_sum, SetLike.val_smul, Int.cast_smul_eq_zsmul, c] using
      (congrArg Subtype.val (B.sum_equivFun ⟨l, hlL⟩)).symm
  have hinner_l : ⟪(u : EuclideanSpace ℝ (Fin m)), l⟫ = ((z ⬝ᵥ c : ℤ) : ℝ) := by
    rw [hl_sum, inner_sum, dotProduct, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_smul_right, ← floor_inner_basis_cast hclean B u i, Int.cast_mul, mul_comm]
  obtain ⟨q, hq⟩ := (mem_orthoLatticeModN_iff.mp u.2).2 l (mem_congruenceLattice_iff.mpr
    ⟨hclean.le_stdEuclideanLattice hlL, memModN_iff.mpr
      ⟨x, hxM, (show l - x = -(x - l) by abel) ▸ Submodule.neg_mem _ hxl⟩⟩)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mpr
    (Int.natAbs_dvd.mpr ⟨q, Int.cast_injective (α := ℝ) (hinner_l.symm.trans hq)⟩)

/-- Group homomorphism `Φ_B : M^{⊥_N} →ₗ[ℤ] (M_B)^{⊥_{|N|}}` sending `u ∈ M^{⊥_N}` to
`(⟪u, B_i⟫)_{i < n}` in `ℤ^n`. -/
noncomputable def phiHom (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) :
    orthoLatticeModN N M →ₗ[ℤ] modSubgroupOrthoLattice N.natAbs (modImage hclean hM hML B) where
  toFun u :=
    ⟨intToEuclid (fun i ↦ ⌊⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫⌋),
      phiVec_mem_modSubgroupOrthoLattice hclean hM hML B u⟩
  map_add' u v := Subtype.ext <| by
    dsimp only [Submodule.coe_add]; rw [← intToEuclid_add]; congr 1; ext i
    refine Int.cast_injective (α := ℝ) ?_
    rw [Pi.add_apply, Int.cast_add, ← Submodule.coe_add, floor_inner_basis_cast hclean B (u + v) i,
      floor_inner_basis_cast hclean B u i, floor_inner_basis_cast hclean B v i,
      Submodule.coe_add, inner_add_left]
  map_smul' c u := Subtype.ext <| by
    dsimp only [RingHom.id_apply, SetLike.val_smul]; rw [← intToEuclid_zsmul]; congr 1; ext i
    refine Int.cast_injective (α := ℝ) ?_
    rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, ← SetLike.val_smul,
      floor_inner_basis_cast hclean B (c • u) i, floor_inner_basis_cast hclean B u i,
      SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ c u.1, real_inner_smul_left]

lemma phiHom_def (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) (u : orthoLatticeModN N M) :
    (phiHom hclean hM hML B u : EuclideanSpace ℝ (Fin n)) = intToEuclid (fun i ↦
      ⌊⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫⌋) := by rfl

@[simp, grind =]
lemma phiHom_apply (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) (u : orthoLatticeModN N M)
    (i : Fin n) :
    (phiHom hclean hM hML B u : EuclideanSpace ℝ (Fin n)) i =
      ⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫ := by
  rw [phiHom_def, intToEuclid_apply]; exact floor_inner_basis_cast hclean B u i

/-- The kernel of `Φ_B` is `orthoLattice L` (independent of the choice of basis `B` of `L`). -/
theorem phiHom_eq_zero_iff (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) (u : orthoLatticeModN N M) :
    (phiHom hclean hM hML B u : EuclideanSpace ℝ (Fin n)) = 0 ↔
      (u : EuclideanSpace ℝ (Fin m)) ∈ orthoLattice L := by
  rw [mem_orthoLattice_iff_inner_eq_zero]
  refine ⟨fun h0 ↦ ⟨orthoLatticeModN_le_stdEuclideanLattice N M u.2, fun w hw ↦ ?_⟩,
    fun ⟨_, horth⟩ ↦ by ext i; rw [phiHom_apply, PiLp.zero_apply]; exact horth (B i).1 (B i).2⟩
  let c := B.equivFun ⟨w, hw⟩
  have hw_sum : w = ∑ i : Fin n, (c i : ℝ) • (B i : EuclideanSpace ℝ (Fin m)) := by
    have hrepr := congrArg Subtype.val (B.sum_equivFun ⟨w, hw⟩)
    simpa only [Submodule.coe_sum, SetLike.val_smul, Int.cast_smul_eq_zsmul, c] using hrepr.symm
  rw [hw_sum, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : ⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫ = 0 := by
    simpa [phiHom_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h0
  rw [real_inner_smul_right, hi, mul_zero]

/-- Submodule-level kernel identity `ker(Φ_B) = L^⊥` inside `M^{⊥_N}`. -/
theorem ker_phiHom (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) :
    LinearMap.ker (phiHom hclean hM hML B) =
      (orthoLattice L).submoduleOf (orthoLatticeModN N M) := by
  ext u; rw [LinearMap.mem_ker, Subtype.ext_iff]; exact phiHom_eq_zero_iff hclean hM hML B u

/-- Cauchy–Schwarz upper bound on `‖Φ_B(u)‖`: `‖Φ_B(u)‖ ≤ ‖u‖ * √n * σ(B)`. -/
theorem norm_phiHom_le (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) (u : orthoLatticeModN N M) :
    ‖(phiHom hclean hM hML B u : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖(u : EuclideanSpace ℝ (Fin m))‖ * Real.sqrt n * basisSizeOfBasis B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (phiHom hclean hM hML B u : EuclideanSpace ℝ (Fin 0)) 0, norm_zero]; simp
  · rw [← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (basisSizeOfBasis_nonneg B))]
    have hlhs_sq : ‖(phiHom hclean hM hML B u : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        ∑ i : Fin n, ⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [phiHom_apply, Real.norm_eq_abs, sq_abs]
    have hcs : ∑ i : Fin n,
        ⟪(u : EuclideanSpace ℝ (Fin m)), (B i : EuclideanSpace ℝ (Fin m))⟫ ^ 2 ≤
        ‖(u : EuclideanSpace ℝ (Fin m))‖ ^ 2 *
          ∑ i : Fin n, ‖(B i : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have h2 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin m)) (B i : EuclideanSpace ℝ (Fin m))) 2
      rwa [sq_abs, mul_pow] at h2
    have hrhs_sq : (‖(u : EuclideanSpace ℝ (Fin m))‖ * Real.sqrt n * basisSizeOfBasis B) ^ 2 =
        ‖(u : EuclideanSpace ℝ (Fin m))‖ ^ 2 *
          ∑ i : Fin n, ‖(B i : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
      rw [mul_assoc, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), basisSizeOfBasis_def,
        mul_basisSize_sq hn]
    linarith

/-- **Size lower bound outside `L^⊥` for an arbitrary basis `B` of `L`**: for `0 < n`, `N ≠ 0`,
and any `u ∈ M^{⊥_N} \ L^⊥`, `λ_1((M_B)^{⊥_{|N|}}) / (√n * σ(B)) ≤ ‖u‖`. -/
theorem norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice_basis (hn : 0 < n) (hN : N ≠ 0)
    (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ orthoLatticeModN N M) (huL : u ∉ orthoLattice L) :
    ZLattice.sublatticeSuccessiveMin
      (modSubgroupOrthoLattice N.natAbs (modImage hclean hM hML B))
      ⟨0, by rw [finrank_modSubgroupOrthoLattice (Int.natAbs_ne_zero.mpr hN)]; exact hn⟩ /
      (Real.sqrt n * basisSizeOfBasis B) ≤ ‖u‖ := by
  let S := modSubgroupOrthoLattice N.natAbs (modImage hclean hM hML B)
  have hrankS : 0 < Module.finrank ℤ S := by
    rw [finrank_modSubgroupOrthoLattice (Int.natAbs_ne_zero.mpr hN)]; exact hn
  let v := phiHom hclean hM hML B ⟨u, hu⟩
  have hv0 : (v : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    fun h0 ↦ huL ((phiHom_eq_zero_iff hclean hM hML B ⟨u, hu⟩).mp h0)
  have hB1 : 1 ≤ basisSizeOfBasis B := one_le_basisSizeOfBasis hclean.le_stdEuclideanLattice B hn
  rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (by linarith))]
  calc ZLattice.sublatticeSuccessiveMin S ⟨0, hrankS⟩
      ≤ ‖(v : EuclideanSpace ℝ (Fin n))‖ :=
        ZLattice.sublatticeSuccessiveMin_zero_le_norm S v.2 hv0 hrankS
    _ ≤ ‖u‖ * Real.sqrt n * basisSizeOfBasis B := norm_phiHom_le hclean hM hML B ⟨u, hu⟩
    _ = ‖u‖ * (Real.sqrt n * basisSizeOfBasis B) := mul_assoc _ _ _

/-- **Size lower bound outside `L^⊥` for a `μ`-bounded basis `B` of `L`**: if `σ(B) ≤ μ`, `0 < n`,
`N ≠ 0`, and `u ∈ M^{⊥_N} \ L^⊥`, then `λ_1((M_B)^{⊥_{|N|}}) / (√n * μ) ≤ ‖u‖`. -/
theorem norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice {μ : ℝ} (hn : 0 < n) (hN : N ≠ 0)
    (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) (hB : basisSizeOfBasis B ≤ μ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ orthoLatticeModN N M) (huL : u ∉ orthoLattice L) :
    ZLattice.sublatticeSuccessiveMin
      (modSubgroupOrthoLattice N.natAbs (modImage hclean hM hML B))
      ⟨0, by rw [finrank_modSubgroupOrthoLattice (Int.natAbs_ne_zero.mpr hN)]; exact hn⟩ /
      (Real.sqrt n * μ) ≤ ‖u‖ := by
  let S := modSubgroupOrthoLattice N.natAbs (modImage hclean hM hML B)
  have hrankS : 0 < Module.finrank ℤ S := by
    rw [finrank_modSubgroupOrthoLattice (Int.natAbs_ne_zero.mpr hN)]; exact hn
  have hB1 : 1 ≤ basisSizeOfBasis B := one_le_basisSizeOfBasis hclean.le_stdEuclideanLattice B hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  exact (div_le_div_of_nonneg_left (ZLattice.sublatticeSuccessiveMin_pos S ⟨0, hrankS⟩).le
      (mul_pos hsqrt_pos (by linarith)) (mul_le_mul_of_nonneg_left hB hsqrt_pos.le)).trans
    (norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice_basis hn hN hclean hM hML B hu huL)

/-- Specialization of `norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice` under
`IsCompleteIntLattice L`. -/
theorem IsCompleteIntLattice.norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice {μ : ℝ}
    (hL : IsCompleteIntLattice L) (hn : 0 < n) (hN : N ≠ 0)
    (hM : M ≤ ZLattice.stdEuclideanLattice m) (hML : SublatticeModN N M L)
    (B : Module.Basis (Fin n) ℤ L) (hB : basisSizeOfBasis B ≤ μ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ orthoLatticeModN N M) (huL : u ∉ orthoLattice L) :
    ZLattice.sublatticeSuccessiveMin
      (modSubgroupOrthoLattice N.natAbs (modImage (hL.isModNClean N) hM hML B))
      ⟨0, by rw [finrank_modSubgroupOrthoLattice (Int.natAbs_ne_zero.mpr hN)]; exact hn⟩ /
      (Real.sqrt n * μ) ≤ ‖u‖ :=
  Papers.arxiv_2111_05436.norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice hn hN
    (hL.isModNClean N) hM hML B hB hu huL

end AlgoI

/-- **Counterexample for an arbitrary unbounded basis `B` of a `μ`-small complete lattice `L`**:
there exist a valid HLP instance `IsHLPInstance 1 1 2 101 L M` in `ℤ^3` with `L` complete and
`1`-small, a `ℤ`-basis `B : Module.Basis (Fin 2) ℤ L`, and `u ∈ M^{⊥_{101}} \ L^⊥` such that
`‖u‖ < λ_1((M_B)^{⊥_{101}}) / (√2 * 1)`. -/
theorem counterexample_prop_size_algo1_arbitrary_basis :
    ∃ (L M : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
      (hL : IsCompleteIntLattice L) (hI : IsHLPInstance 1 1 2 101 L M)
      (B : Module.Basis (Fin 2) ℤ L) (u : EuclideanSpace ℝ (Fin 3)),
      u ∈ orthoLatticeModN 101 M ∧ u ∉ orthoLattice L ∧
      ‖u‖ < ZLattice.sublatticeSuccessiveMin
        (modSubgroupOrthoLattice (101 : ℤ).natAbs
          (modImage (hL.isModNClean 101) (isHLPInstance_iff.mp hI).2.2.2.2.2.2.1
            (isHLPInstance_iff.mp hI).2.2.2.2.2.2.2.2 B))
        ⟨0, by rw [finrank_modSubgroupOrthoLattice (by decide)]; decide⟩ / (Real.sqrt 2 * 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := intToEuclid ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := intToEuclid ![0, 1, 0]
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℤ (Set.range ![e₀, e₁])
  have he_li : LinearIndependent ℤ ![e₀, e₁] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have h0 : g 0 = 0 := Int.cast_injective (α := ℝ) <| by
      simpa [Fin.sum_univ_two, e₀, e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have h1 : g 1 = 0 := Int.cast_injective (α := ℝ) <| by
      simpa [Fin.sum_univ_two, e₀, e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    fin_cases i <;> assumption
  let B₀ : Module.Basis (Fin 2) ℤ L := Module.Basis.span he_li
  have hL_std : L ≤ ZLattice.stdEuclideanLattice 3 := Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; fin_cases i <;> exact intToEuclid_mem_stdEuclideanLattice _
  have hspanR2 : ∀ y ∈ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin 3))), y 2 = 0 := by
    refine fun y hy ↦ Submodule.span_induction (fun x hx ↦ Submodule.span_induction
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [e₀, e₁]) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hx)
      (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hy
  have hmemL : ∀ z : Fin 3 → ℤ, intToEuclid z ∈ L ↔ z 2 = 0 := fun z ↦
    ⟨fun hz ↦ Int.cast_injective (α := ℝ) (by simpa using hspanR2 _ (Submodule.subset_span hz)),
    fun hz2 ↦ (show intToEuclid z = z 0 • e₀ + z 1 • e₁ by
        ext j; fin_cases j <;> simp [e₀, e₁, hz2]) ▸
      L.add_mem (L.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (L.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))⟩
  have hL_comp : IsCompleteIntLattice L := isCompleteIntLattice_iff.mpr <|
    le_antisymm (fun x hx ↦ by
      obtain ⟨hxR, hxZ⟩ := mem_completion_iff.mp hx
      obtain ⟨z, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp hxZ
      exact (hmemL z).mpr (Int.cast_injective (α := ℝ) (by simpa using hspanR2 _ hxR)))
      (le_completion hL_std)
  have hsmallL : IsMuSmall 1 L := isMuSmall_iff.mpr ⟨le_rfl, hL_std, 2, B₀, by decide, by
    rw [basisSize_def, Fin.sum_univ_two,
      show (B₀ 0 : EuclideanSpace ℝ (Fin 3)) = e₀ from
        congrArg Subtype.val (Module.Basis.span_apply he_li 0),
      show (B₀ 1 : EuclideanSpace ℝ (Fin 3)) = e₁ from
        congrArg Subtype.val (Module.Basis.span_apply he_li 1),
      show ‖e₀‖ ^ 2 = 1 by rw [norm_sq_intToEuclid, Fin.sum_univ_three]; norm_num,
      show ‖e₁‖ ^ 2 = 1 by rw [norm_sq_intToEuclid, Fin.sum_univ_three]; norm_num]
    norm_num⟩
  let w : EuclideanSpace ℝ (Fin 3) := intToEuclid ![501, 10, 0]
  let M : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℤ {w}
  have hw_memL : w ∈ L := (hmemL ![501, 10, 0]).mpr rfl
  have hM_le_L : M ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_memL)
  have hM_std : M ≤ ZLattice.stdEuclideanLattice 3 := hM_le_L.trans hL_std
  have hw_li : LinearIndependent ℤ ![w] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i
    have h0 : (g 0 : ℝ) * 501 = 0 := by
      simpa [Fin.sum_univ_one, w] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    exact_mod_cast (by linarith : (g 0 : ℝ) = 0)
  have hrankM : Module.finrank ℤ M = 1 := by
    rw [show M = Submodule.span ℤ (Set.range ![w]) by
      change Submodule.span ℤ {w} = _; congr 1; ext; simp,
      Module.finrank_eq_card_basis (Module.Basis.span hw_li), Fintype.card_fin]
  have hML : SublatticeModN 101 M L := sublatticeModN_of_le 101 hM_le_L
  have hI : IsHLPInstance 1 1 2 101 L M := isHLPInstance_iff.mpr
    ⟨le_rfl, le_rfl, by decide, by decide, hsmallL,
      by rw [Module.finrank_eq_card_basis B₀, Fintype.card_fin], hM_std, hrankM, hML⟩
  let b₁ : EuclideanSpace ℝ (Fin 3) := intToEuclid ![50, 1, 0]
  have hb_li : LinearIndependent ℤ ![e₀, b₁] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have hg1 : g 1 = 0 := Int.cast_injective (α := ℝ) <| by
      simpa [Fin.sum_univ_two, e₀, b₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    have hg0 : g 0 = 0 := Int.cast_injective (α := ℝ) <| by
      simpa [Fin.sum_univ_two, hg1, e₀, b₁] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    fin_cases i <;> assumption
  have hb_span : Submodule.span ℤ (Set.range ![e₀, b₁]) = L := le_antisymm
    (Submodule.span_le.mpr <| by rintro _ ⟨i, rfl⟩; fin_cases i <;> exact (hmemL _).mpr rfl)
    (Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact (show e₁ = b₁ - (50 : ℤ) • e₀ by ext j; fin_cases j <;> simp [e₀, e₁, b₁]) ▸
          Submodule.sub_mem _ (Submodule.subset_span ⟨1, rfl⟩)
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)))
  let B : Module.Basis (Fin 2) ℤ L := (Module.Basis.span hb_li).map (LinearEquiv.ofEq _ _ hb_span)
  let u : EuclideanSpace ℝ (Fin 3) := intToEuclid ![5, 2, 0]
  have hu_mem : u ∈ orthoLatticeModN 101 M := (mem_orthoLatticeModN_iff_forall_mem hM_std).mpr
    ⟨intToEuclid_mem_stdEuclideanLattice _, fun y hy ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨c * 25, by
        rw [← Int.cast_smul_eq_zsmul ℝ c w, real_inner_smul_right, inner_intToEuclid, dotProduct,
          Fin.sum_univ_three]; push_cast; ring⟩⟩
  have hu_not_ortho : u ∉ orthoLattice L := fun huL ↦ by
    have h0 := (mem_orthoLattice_iff_inner_eq_zero.mp huL).2 e₀ (Submodule.subset_span ⟨0, rfl⟩)
    rw [inner_intToEuclid, dotProduct, Fin.sum_univ_three] at h0; norm_num at h0
  refine ⟨L, M, hL_comp, hI, B, u, hu_mem, hu_not_ortho, ?_⟩
  let S := modSubgroupOrthoLattice (101 : ℤ).natAbs
    (modImage (hL_comp.isModNClean 101) hM_std hML B)
  have hw_repr : B.equivFun ⟨w, hw_memL⟩ = ![1, 10] := by
    have hw_lin : (⟨w, hw_memL⟩ : L) = B 0 + (10 : ℤ) • B 1 := Subtype.ext <| by
      rw [Submodule.coe_add, SetLike.val_smul,
        show (B 0 : EuclideanSpace ℝ (Fin 3)) = e₀ from
          congrArg Subtype.val (Module.Basis.span_apply hb_li 0),
        show (B 1 : EuclideanSpace ℝ (Fin 3)) = b₁ from
          congrArg Subtype.val (Module.Basis.span_apply hb_li 1)]
      ext j; fin_cases j <;> norm_num [w, e₀, b₁]
    rw [hw_lin, map_add, map_smul]; ext i; fin_cases i <;> simp
  have ha_mem : intPiMod (101 : ℤ).natAbs 2 ![1, 10] ∈
      modImage (hL_comp.isModNClean 101) hM_std hML B :=
    (mem_modImage_iff _ hM_std hML B).mpr ⟨w, Submodule.subset_span rfl, by
      rw [coordModN_of_mem (hL_comp.isModNClean 101) B hw_memL]
      ext i; simp [piMod_apply, hw_repr]⟩
  obtain ⟨a, ha_li, haS⟩ := ZLattice.exists_linearIndependent_norm_eq_sublatticeSuccessiveMin S
  let idx0 : Fin (Module.finrank ℤ S) :=
    ⟨0, by rw [finrank_modSubgroupOrthoLattice (by decide)]; decide⟩
  obtain ⟨ha0_Z, ha0_orth⟩ := mem_modSubgroupOrthoLattice_iff.mp (haS idx0).1
  obtain ⟨t, ht_eq⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp ha0_Z
  have ht_ne : t ≠ 0 := fun h ↦ ha_li.ne_zero idx0 (by rw [← ht_eq, h, intToEuclid_zero])
  have hmod101 : ((t 0 + 10 * t 1 : ℤ) : ZMod (101 : ℤ).natAbs) = 0 := by
    have hdot := ha0_orth _ ha_mem
    rw [show piMod (101 : ℤ).natAbs 2 ⟨a idx0, ha0_Z⟩ = intPiMod (101 : ℤ).natAbs 2 t by
      rw [show (⟨a idx0, ha0_Z⟩ : ZLattice.stdEuclideanLattice 2) =
        ⟨intToEuclid t, intToEuclid_mem_stdEuclideanLattice t⟩ from Subtype.ext ht_eq.symm,
        piMod_intToEuclid]] at hdot
    simpa [dotProduct, Fin.sum_univ_two, intPiMod_apply, mul_comm] using hdot
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (101 : ℤ).natAbs).mp hmod101
  have hdvd_sq : (101 : ℤ) ∣ t 0 ^ 2 + t 1 ^ 2 := ⟨q * (t 0 - 10 * t 1) + t 1 ^ 2, by
    have hq101 : t 0 + 10 * t 1 = 101 * q := by simpa using hq
    linear_combination (t 0 - 10 * t 1) * hq101⟩
  have htsq_pos : 0 < t 0 ^ 2 + t 1 ^ 2 := by
    by_contra! hle
    have ht0 : t 0 = 0 := by nlinarith [sq_nonneg (t 0), sq_nonneg (t 1)]
    have ht1 : t 1 = 0 := by nlinarith [sq_nonneg (t 0), sq_nonneg (t 1)]
    exact ht_ne (funext fun i ↦ by fin_cases i <;> assumption)
  have ha0_sq : (101 : ℝ) ≤ ‖a idx0‖ ^ 2 := by
    rw [← ht_eq, norm_sq_intToEuclid, Fin.sum_univ_two]
    exact_mod_cast Int.le_of_dvd htsq_pos hdvd_sq
  have hu_sq : ‖u‖ ^ 2 = 29 := by rw [norm_sq_intToEuclid, Fin.sum_univ_three]; norm_num
  rw [(haS idx0).2.symm, mul_one, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)),
    ← sq_lt_sq₀ (mul_nonneg (norm_nonneg u) (Real.sqrt_nonneg 2)) (norm_nonneg (a idx0)),
    mul_pow, hu_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Sublattice `N_I = span_ℤ {u_k | k < m - n}` constructed in Step (3) of Algorithm I. -/
noncomputable def algoISublattice {m ℓ : ℕ} (n : ℕ)
    (u : Fin ℓ → EuclideanSpace ℝ (Fin m)) : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℤ {v | ∃ k : Fin ℓ, k.1 < m - n ∧ v = u k}

lemma algoISublattice_def {m ℓ : ℕ} (n : ℕ) (u : Fin ℓ → EuclideanSpace ℝ (Fin m)) :
    algoISublattice n u = Submodule.span ℤ {v | ∃ k : Fin ℓ, k.1 < m - n ∧ v = u k} := by rfl

@[simp, grind =]
theorem algoISublattice_eq_span_range {m ℓ : ℕ} (n : ℕ) (hℓ : m - n ≤ ℓ)
    (u : Fin ℓ → EuclideanSpace ℝ (Fin m)) :
    algoISublattice n u =
      Submodule.span ℤ (Set.range fun i : Fin (m - n) ↦ u (Fin.castLE hℓ i)) := by
  rw [algoISublattice_def]; congr 1; ext v
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k.1, hk⟩, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨Fin.castLE hℓ i, i.2, h.symm⟩⟩

/-- If the first `m - n` vectors of a `ℤ`-linearly independent tuple `u` lie in `orthoLattice L`
where `L ≤ ℤ^m` has rank `n`, then `orthoLattice (algoISublattice n u) = completion L`. -/
theorem orthoLattice_algoISublattice_eq_completion_of_mem {m ℓ n : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : L ≤ ZLattice.stdEuclideanLattice m)
    (hrankL : Module.finrank ℤ L = n) (hℓ : m - n ≤ ℓ)
    {u : Fin ℓ → EuclideanSpace ℝ (Fin m)} (hli : LinearIndependent ℤ u)
    (hmem : ∀ k : Fin ℓ, k.1 < m - n → u k ∈ orthoLattice L) :
    orthoLattice (algoISublattice n u) = completion L := by
  have hsub_li : LinearIndependent ℤ (fun i : Fin (m - n) ↦ u (Fin.castLE hℓ i)) :=
    hli.comp (Fin.castLE hℓ) (Fin.castLE_injective hℓ)
  refine orthoLattice_eq_completion_of_le hL
    (by rw [algoISublattice_eq_span_range n hℓ u, Submodule.span_le]
        rintro _ ⟨i, rfl⟩; exact hmem (Fin.castLE hℓ i) i.2)
    (by rw [algoISublattice_eq_span_range n hℓ u,
          Module.finrank_eq_card_basis (Module.Basis.span hsub_li), Fintype.card_fin,
          finrank_orthoLattice hL, hrankL])

/-- **Soundness of Algorithm I**: if `u : Module.Basis (Fin ℓ) ℤ (M^{⊥_N})` (`m - n ≤ ℓ`,
`0 < n < m`, `N ≠ 0`) is norm-monotone and its `(m - n)`-th vector has norm strictly below
`λ_1((M_B)^{⊥_{|N|}}) / (√n * μ)` for some `μ`-bounded basis `B` of a clean sublattice `L` of rank
`n`, then `(algoISublattice n u)^⊥ = \overline{L}`. -/
theorem orthoLattice_algoISublattice_eq_completion {m ℓ n : ℕ} {μ : ℝ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hn : 0 < n) (hmn : n < m) (hN : N ≠ 0)
    (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) (hB : basisSizeOfBasis B ≤ μ)
    (hℓ : m - n ≤ ℓ) (u : Module.Basis (Fin ℓ) ℤ (orthoLatticeModN N M))
    (hmono : Monotone (fun k : Fin ℓ ↦ ‖(u k : EuclideanSpace ℝ (Fin m))‖))
    (hshort : ‖(u ⟨m - n - 1, by omega⟩ : EuclideanSpace ℝ (Fin m))‖ <
      ZLattice.sublatticeSuccessiveMin
        (modSubgroupOrthoLattice N.natAbs (modImage hclean hM hML B))
        ⟨0, by rw [finrank_modSubgroupOrthoLattice (Int.natAbs_ne_zero.mpr hN)]; exact hn⟩ /
        (Real.sqrt n * μ)) :
    orthoLattice (algoISublattice n (fun k ↦ (u k : EuclideanSpace ℝ (Fin m)))) = completion L := by
  refine orthoLattice_algoISublattice_eq_completion_of_mem hclean.le_stdEuclideanLattice
    (by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]) hℓ
    (u.linearIndependent.map' (orthoLatticeModN N M).subtype (orthoLatticeModN N M).ker_subtype)
    fun k hk ↦ ?_
  by_contra hnot
  have hge := norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice hn hN hclean hM hML B hB
    (u k).2 hnot
  have hle_last := hmono (show k ≤ ⟨m - n - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
  linarith

/-- **HLP solution guarantee for Algorithm I**: under `orthoLattice_algoISublattice_eq_completion`,
every `ℤ`-basis `b` of `orthoLattice (algoISublattice n u)` satisfies `IsHLPSolution μ N M L`. -/
theorem isHLPSolution_of_algoISublattice {m ℓ r n : ℕ} {μ : ℝ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hI : IsHLPInstance μ r n N L M)
    (hmn : n < m) (hN : N ≠ 0) (hclean : IsModNClean N L)
    (B : Module.Basis (Fin n) ℤ L) (hB : basisSizeOfBasis B ≤ μ)
    (hℓ : m - n ≤ ℓ) (u : Module.Basis (Fin ℓ) ℤ (orthoLatticeModN N M))
    (hmono : Monotone (fun k : Fin ℓ ↦ ‖(u k : EuclideanSpace ℝ (Fin m))‖))
    (hshort : ‖(u ⟨m - n - 1, by omega⟩ : EuclideanSpace ℝ (Fin m))‖ <
      ZLattice.sublatticeSuccessiveMin
        (modSubgroupOrthoLattice N.natAbs
          (modImage hclean (isHLPInstance_iff.mp hI).2.2.2.2.2.2.1
            (isHLPInstance_iff.mp hI).2.2.2.2.2.2.2.2 B))
        ⟨0, by
          rw [finrank_modSubgroupOrthoLattice (Int.natAbs_ne_zero.mpr hN)]
          have := (isHLPInstance_iff.mp hI).2.1; have := (isHLPInstance_iff.mp hI).2.2.1; omega⟩ /
        (Real.sqrt n * μ))
    (b : Module.Basis (Fin n) ℤ
      (orthoLattice (algoISublattice n (fun k ↦ (u k : EuclideanSpace ℝ (Fin m)))))) :
    IsHLPSolution μ N M L (fun i ↦ (b i : EuclideanSpace ℝ (Fin m))) := by
  obtain ⟨-, hr1, hrn, -, hsmall, hrankL, hM, -, hML⟩ := isHLPInstance_iff.mp hI
  let bComp := b.map (LinearEquiv.ofEq _ _ (orthoLattice_algoISublattice_eq_completion (by omega)
    hmn hN hclean hM hML B hB hℓ u hmono hshort))
  simpa [bComp] using (isHLPCandidate_iff.mpr ⟨hsmall, hrankL, hML⟩).isHLPSolution_of_basis bComp

/-! ### Sublattice `Q`, general successive-minima lower bound, and Algorithm II -/

section SublatticeQ

variable {m n : ℕ} {N : ℤ} {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))}

/-- Sublattice `Q_{B, N} = c_B⁻¹((M_B)_{|N|}) ≤ L` inside `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def sublatticeQ (hclean : IsModNClean N L)
    (hM : M ≤ ZLattice.stdEuclideanLattice m) (hML : SublatticeModN N M L)
    (B : Module.Basis (Fin n) ℤ L) : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  (((modSubgroupCongruenceLattice N.natAbs (modImage hclean hM hML B)).submoduleOf
    (ZLattice.stdEuclideanLattice n)).comap (coordEquiv B).toLinearMap).map L.subtype

lemma sublatticeQ_def (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) :
    sublatticeQ hclean hM hML B =
      (((modSubgroupCongruenceLattice N.natAbs (modImage hclean hM hML B)).submoduleOf
        (ZLattice.stdEuclideanLattice n)).comap (coordEquiv B).toLinearMap).map L.subtype := by rfl

@[simp, grind =]
lemma mem_sublatticeQ_iff (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ sublatticeQ hclean hM hML B ↔
      ∃ hxL : x ∈ L, (coordEquiv B ⟨x, hxL⟩ : EuclideanSpace ℝ (Fin n)) ∈
        modSubgroupCongruenceLattice N.natAbs (modImage hclean hM hML B) := by
  rw [sublatticeQ_def, Submodule.mem_map]
  exact ⟨fun ⟨⟨y, hyL⟩, hy, hEq⟩ ↦ hEq ▸ ⟨hyL, hy⟩, fun ⟨hxL, hx⟩ ↦ ⟨⟨x, hxL⟩, hx, rfl⟩⟩

theorem mem_sublatticeQ_iff_coordModN (hclean : IsModNClean N L)
    (hM : M ≤ ZLattice.stdEuclideanLattice m) (hML : SublatticeModN N M L)
    (B : Module.Basis (Fin n) ℤ L) {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ sublatticeQ hclean hM hML B ↔ ∃ hxL : x ∈ L,
      coordModN hclean B ⟨x, le_congruenceLattice N hclean.le_stdEuclideanLattice hxL⟩ ∈
        modImage hclean hM hML B := by
  rw [mem_sublatticeQ_iff]; refine exists_congr fun hxL ↦ ?_
  rw [mem_modSubgroupCongruenceLattice_iff, coordModN_of_mem hclean B hxL]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(coordEquiv B ⟨x, hxL⟩).2, h⟩⟩

lemma sublatticeQ_le (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) :
    sublatticeQ hclean hM hML B ≤ L := fun _ hx ↦ ((mem_sublatticeQ_iff hclean hM hML B).mp hx).1

/-- Canonical `ℤ`-linear isomorphism `Q_{B, N} ≃ₗ[ℤ] (M_B)_{|N|}` induced by `coordEquiv B`. -/
noncomputable def sublatticeQEquiv (hclean : IsModNClean N L)
    (hM : M ≤ ZLattice.stdEuclideanLattice m) (hML : SublatticeModN N M L)
    (B : Module.Basis (Fin n) ℤ L) :
    sublatticeQ hclean hM hML B ≃ₗ[ℤ]
      modSubgroupCongruenceLattice N.natAbs (modImage hclean hM hML B) where
  toFun q := ⟨(coordEquiv B ⟨q.1, sublatticeQ_le hclean hM hML B q.2⟩).1,
    ((mem_sublatticeQ_iff hclean hM hML B).mp q.2).2⟩
  map_add' q₁ q₂ := Subtype.ext <| by
    dsimp only [Submodule.coe_add]
    have hEq : (⟨q₁.1 + q₂.1, sublatticeQ_le hclean hM hML B (q₁ + q₂).2⟩ : L) =
        ⟨q₁.1, sublatticeQ_le hclean hM hML B q₁.2⟩ +
          ⟨q₂.1, sublatticeQ_le hclean hM hML B q₂.2⟩ := rfl
    rw [hEq, map_add, Submodule.coe_add]
  map_smul' c q := Subtype.ext <| by
    dsimp only [RingHom.id_apply, SetLike.val_smul]
    have hEq : (⟨c • q.1, sublatticeQ_le hclean hM hML B (c • q).2⟩ : L) =
        c • ⟨q.1, sublatticeQ_le hclean hM hML B q.2⟩ := rfl
    rw [hEq, map_smul, SetLike.val_smul]
  invFun v :=
    ⟨((coordEquiv B).symm ⟨v.1, modSubgroupCongruenceLattice_le_stdEuclideanLattice _ _ v.2⟩).1,
      (mem_sublatticeQ_iff hclean hM hML B).mpr
        ⟨((coordEquiv B).symm ⟨v.1, _⟩).2, by rw [LinearEquiv.apply_symm_apply]; exact v.2⟩⟩
  left_inv q := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val ((coordEquiv B).symm_apply_apply _)
  right_inv v := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val ((coordEquiv B).apply_symm_apply _)

/-- **Identity `Q = M_N ∩ L`**: `sublatticeQ hclean hM hML B = congruenceLattice N M ⊓ L`. -/
theorem sublatticeQ_eq_inf (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) :
    sublatticeQ hclean hM hML B = congruenceLattice N M ⊓ L := by
  ext q; rw [mem_sublatticeQ_iff_coordModN, Submodule.mem_inf]
  constructor
  · rintro ⟨hqL, hq_img⟩
    obtain ⟨x, hxM, hxeq⟩ := (mem_modImage_iff hclean hM hML B).mp hq_img
    have hker : (⟨q, le_congruenceLattice N hclean.le_stdEuclideanLattice hqL⟩ :
        congruenceLattice N L) - ⟨x, (sublatticeModN_iff_le_congruenceLattice hM).mp hML hxM⟩ ∈
        LinearMap.ker (coordModN hclean B) := by rw [LinearMap.mem_ker, map_sub, hxeq, sub_self]
    exact ⟨mem_congruenceLattice_iff.mpr ⟨hclean.le_stdEuclideanLattice hqL,
      memModN_iff.mpr ⟨x, hxM, (mem_ker_coordModN_iff hclean B).mp hker⟩⟩, hqL⟩
  · rintro ⟨hqMN, hqL⟩; refine ⟨hqL, ?_⟩
    rw [modImage_eq_map_congruenceLattice]
    exact Submodule.mem_map.mpr
      ⟨⟨q, le_congruenceLattice N hclean.le_stdEuclideanLattice hqL⟩, hqMN, rfl⟩

/-- Index equality `(L : M_N ∩ L) = (ℤ^n : (M_B)_{|N|})`. -/
theorem card_quotient_inf_congruenceLattice_eq (hclean : IsModNClean N L)
    (hM : M ≤ ZLattice.stdEuclideanLattice m) (hML : SublatticeModN N M L)
    (B : Module.Basis (Fin n) ℤ L) :
    Nat.card (L ⧸ (congruenceLattice N M ⊓ L).submoduleOf L) =
      Nat.card (ZLattice.stdEuclideanLattice n ⧸
        (modSubgroupCongruenceLattice N.natAbs (modImage hclean hM hML B)).submoduleOf
          (ZLattice.stdEuclideanLattice n)) := by
  rw [← sublatticeQ_eq_inf hclean hM hML B]
  refine Nat.card_congr (Submodule.Quotient.equiv _ _ (coordEquiv B) ?_).toEquiv
  ext x; rw [Submodule.mem_map]
  refine ⟨fun ⟨y, hyQ, h⟩ ↦ h ▸ ((mem_sublatticeQ_iff hclean hM hML B).mp hyQ).2, fun hx ↦
    ⟨(coordEquiv B).symm x, (mem_sublatticeQ_iff hclean hM hML B).mpr
      ⟨((coordEquiv B).symm x).2, by
        change ((coordEquiv B ((coordEquiv B).symm x) : ZLattice.stdEuclideanLattice n) :
          EuclideanSpace ℝ (Fin n)) ∈ _
        rwa [(coordEquiv B).apply_symm_apply]⟩, (coordEquiv B).apply_symm_apply x⟩⟩

/-- Real cast of `(L : M_N ∩ L)` equals `covolume ((M_B)_{|N|}) volume` when `N ≠ 0`. -/
theorem cast_card_quotient_inf_congruenceLattice_eq_covolume (hN : N ≠ 0)
    (hclean : IsModNClean N L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L) :
    ((Nat.card (L ⧸ (congruenceLattice N M ⊓ L).submoduleOf L) : ℕ) : ℝ) =
      ZLattice.covolume (modSubgroupCongruenceLattice N.natAbs (modImage hclean hM hML B))
        volume := by
  let S := modSubgroupCongruenceLattice N.natAbs (modImage hclean hM hML B)
  have hNZ : (N.natAbs : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  have hEq : congruenceLattice (N.natAbs : ℤ) S = S :=
    congruenceLattice_modSubgroupCongruenceLattice N.natAbs (modImage hclean hM hML B)
  have : IsZLattice ℝ S :=
    { span_top := by rw [← hEq]; exact (isZLattice_congruenceLattice hNZ S).span_top }
  rw [card_quotient_inf_congruenceLattice_eq hclean hM hML B,
    ← ZLattice.sublatticeCovolume_eq_covolume S,
    ZLattice.sublatticeCovolume_eq_mul_of_le_same_rank
      (modSubgroupCongruenceLattice_le_stdEuclideanLattice _ _)
      (by rw [finrank_modSubgroupCongruenceLattice (Int.natAbs_ne_zero.mpr hN),
        finrank_stdEuclideanLattice]),
    ZLattice.sublatticeCovolume_eq_covolume, covolume_stdEuclideanLattice, mul_one]

/-- **Index divisibility `|N|^{n - r} ∣ (L : M_N ∩ L)`** for `IsHLPInstance μ r n N L M`, `N ≠ 0`,
and `IsModNClean N L`. -/
theorem index_sublatticeQ_dvd {r : ℕ} {μ : ℝ} (hN : N ≠ 0) (hI : IsHLPInstance μ r n N L M)
    (hclean : IsModNClean N L) (B : Module.Basis (Fin n) ℤ L) :
    N.natAbs ^ (n - r) ∣ Nat.card (L ⧸ (congruenceLattice N M ⊓ L).submoduleOf L) := by
  obtain ⟨-, -, hrn, -, -, -, hM, hrankM, hML⟩ := isHLPInstance_iff.mp hI
  have hk : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have : NeZero N.natAbs := ⟨hk⟩
  set img := modImage hclean hM hML B
  rw [card_quotient_inf_congruenceLattice_eq hclean hM hML B]
  let compMap : ZLattice.stdEuclideanLattice n →ₗ[ℤ] ((Fin n → ZMod N.natAbs) ⧸ img) :=
    img.mkQ.comp (piMod N.natAbs n)
  have hcomp_ker : LinearMap.ker compMap =
      (modSubgroupCongruenceLattice N.natAbs img).submoduleOf (ZLattice.stdEuclideanLattice n) := by
    ext v; rw [LinearMap.mem_ker]
    change img.mkQ (piMod N.natAbs n v) = 0 ↔
      (v : EuclideanSpace ℝ (Fin n)) ∈ modSubgroupCongruenceLattice N.natAbs img
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_modSubgroupCongruenceLattice_iff]
    exact ⟨fun hv ↦ ⟨v.2, hv⟩, fun ⟨_, hv⟩ ↦ hv⟩
  rw [Nat.card_congr ((Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℤ _)
      (by simpa using hcomp_ker.symm)).trans (compMap.quotKerEquivOfSurjective
        (img.mkQ_surjective.comp (piMod_surjective N.natAbs n)))).toEquiv]
  have hlagrange : N.natAbs ^ n = Nat.card ((Fin n → ZMod N.natAbs) ⧸ img) * Nat.card img := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup img.toAddSubgroup
    rwa [show Nat.card (Fin n → ZMod N.natAbs) = N.natAbs ^ n by
      simp [Nat.card_eq_fintype_card, ZMod.card]] at h1
  have := module_free_of_le_stdEuclideanLattice hM
  have := module_finite_of_le_stdEuclideanLattice hM
  let bM : Module.Basis (Fin r) ℤ M := (Module.Free.chooseBasis ℤ M).reindex
    (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrankM, Fintype.card_fin]))
  let gVec : Fin r → img := fun j ↦
    ⟨coordModN hclean B ⟨(bM j).1, (sublatticeModN_iff_le_congruenceLattice hM).mp hML (bM j).2⟩,
      (mem_modImage_iff hclean hM hML B).mpr ⟨(bM j).1, (bM j).2, rfl⟩⟩
  let ψ : (Fin r → ZMod N.natAbs) →+ img :=
    { toFun := fun a ↦ ∑ j : Fin r, (a j).val • gVec j
      map_zero' := by simp
      map_add' := fun a₁ a₂ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, Submodule.coe_sum, AddSubmonoidClass.coe_nsmul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply,
          nsmul_eq_mul, ZMod.natCast_zmod_val, add_mul] }
  have hψ_surj : Function.Surjective ψ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hxM, rfl⟩ := (mem_modImage_iff hclean hM hML B).mp hy
    let c := bM.equivFun ⟨x, hxM⟩
    refine ⟨fun j ↦ (c j : ZMod N.natAbs), Subtype.ext ?_⟩
    have hx_sum : (⟨x, (sublatticeModN_iff_le_congruenceLattice hM).mp hML hxM⟩ :
        congruenceLattice N L) = ∑ j : Fin r, c j • ⟨(bM j).1,
          (sublatticeModN_iff_le_congruenceLattice hM).mp hML (bM j).2⟩ := Subtype.ext <| by
      simpa only [Submodule.coe_sum, SetLike.val_smul, c] using
        (congrArg Subtype.val (bM.sum_equivFun ⟨x, hxM⟩)).symm
    change (↑(∑ j : Fin r, (c j : ZMod N.natAbs).val • gVec j) : Fin n → ZMod N.natAbs) =
      coordModN hclean B ⟨x, (sublatticeModN_iff_le_congruenceLattice hM).mp hML hxM⟩
    rw [Submodule.coe_sum, hx_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [AddSubmonoidClass.coe_nsmul, map_smul]; ext i; simp [gVec, nsmul_eq_mul, zsmul_eq_mul]
  have hlagrange_r : N.natAbs ^ r = Nat.card img * Nat.card ψ.ker := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
    rw [show Nat.card (Fin r → ZMod N.natAbs) = N.natAbs ^ r by
      simp [Nat.card_eq_fintype_card, ZMod.card],
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv] at h1
    exact h1
  have himg_pos : 0 < Nat.card img := Nat.card_pos_iff.mpr ⟨⟨0, img.zero_mem⟩, inferInstance⟩
  exact ⟨Nat.card ψ.ker, by
    rw [mul_comm]
    refine Nat.eq_of_mul_eq_mul_left himg_pos ?_
    calc Nat.card img * Nat.card ((Fin n → ZMod N.natAbs) ⧸ img)
        = N.natAbs ^ n := by rw [mul_comm, ← hlagrange]
      _ = N.natAbs ^ r * N.natAbs ^ (n - r) := by rw [← pow_add, Nat.add_sub_of_le hrn]
      _ = Nat.card img * (Nat.card ψ.ker * N.natAbs ^ (n - r)) := by rw [hlagrange_r, mul_assoc]⟩

/-- **Exact index `(L : M_N ∩ L) = |N|^{n - r}`** when `covolume ((M_B)_{|N|}) = |N|^{n - r}`. -/
theorem index_sublatticeQ_eq (r : ℕ) (hN : N ≠ 0) (hclean : IsModNClean N L)
    (hM : M ≤ ZLattice.stdEuclideanLattice m) (hML : SublatticeModN N M L)
    (B : Module.Basis (Fin n) ℤ L)
    (hvol : ZLattice.covolume (modSubgroupCongruenceLattice N.natAbs (modImage hclean hM hML B))
      volume = (N.natAbs : ℝ) ^ (n - r)) :
    Nat.card (L ⧸ (congruenceLattice N M ⊓ L).submoduleOf L) = N.natAbs ^ (n - r) := by
  have hcast := cast_card_quotient_inf_congruenceLattice_eq_covolume hN hclean hM hML B
  rw [hvol, ← Nat.cast_pow] at hcast; exact Nat.cast_injective hcast

/-- Specialization of `index_sublatticeQ_dvd` for a complete integer lattice `L` and `0 < N`. -/
theorem IsCompleteIntLattice.index_sublatticeQ_dvd {r : ℕ} {μ : ℝ} (hN : 0 < N)
    (hL : IsCompleteIntLattice L) (hI : IsHLPInstance μ r n N L M)
    (B : Module.Basis (Fin n) ℤ L) :
    N.natAbs ^ (n - r) ∣ Nat.card (L ⧸ (congruenceLattice N M ⊓ L).submoduleOf L) :=
  Papers.arxiv_2111_05436.index_sublatticeQ_dvd hN.ne' hI (hL.isModNClean N) B

/-- Specialization of `index_sublatticeQ_eq` for a complete integer lattice `L` and `0 < N`. -/
theorem IsCompleteIntLattice.index_sublatticeQ_eq (r : ℕ) (hN : 0 < N)
    (hL : IsCompleteIntLattice L) (hM : M ≤ ZLattice.stdEuclideanLattice m)
    (hML : SublatticeModN N M L) (B : Module.Basis (Fin n) ℤ L)
    (hvol : ZLattice.covolume
      (modSubgroupCongruenceLattice N.natAbs (modImage (hL.isModNClean N) hM hML B))
      volume = (N : ℝ) ^ (n - r)) :
    Nat.card (L ⧸ (congruenceLattice N M ⊓ L).submoduleOf L) = N.natAbs ^ (n - r) := by
  refine Papers.arxiv_2111_05436.index_sublatticeQ_eq r hN.ne' (hL.isModNClean N) hM hML B ?_
  rwa [show (N.natAbs : ℝ) = (N : ℝ) by
    rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg hN.le]]

end SublatticeQ

private lemma linearIndependent_snoc {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {w : Fin k → E} (hw : LinearIndependent ℝ w) {y : E}
    (hy : y ∉ Submodule.span ℝ (Set.range w)) :
    LinearIndependent ℝ (Fin.snoc (α := fun _ ↦ E) w y) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg; rw [Fin.sum_univ_castSucc] at hg; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hgl : g (Fin.last k) = 0 := by
    by_contra hne
    have heq : y = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • w i := by
      have h1 : g (Fin.last k) • y = -∑ i : Fin k, g i.castSucc • w i :=
        eq_neg_of_add_eq_zero_right hg
      rw [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ hne]
    exact hy (heq ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  rw [hgl, zero_smul, add_zero] at hg
  exact Fin.lastCases hgl (fun i ↦ hw (fun j ↦ g j.castSucc) hg i)

private lemma exists_extending_minima_basis {m n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} [DiscreteTopology Λ]
    (hrankΛ : Module.finrank ℤ Λ = m) (hnm : n < m)
    (v₀ : Fin (n + 1) → EuclideanSpace ℝ (Fin m))
    (hv₀_li : LinearIndependent ℝ v₀) (hv₀_mem : ∀ i, v₀ i ∈ Λ) :
    ∀ k : ℕ, (hk : k ≤ m - (n + 1)) → ∃ w : Fin (n + 1 + k) → EuclideanSpace ℝ (Fin m),
      LinearIndependent ℝ w ∧ (∀ i, w i ∈ Λ) ∧
      ∏ i : Fin (n + 1 + k), ‖w i‖ ≤ (∏ i : Fin (n + 1), ‖v₀ i‖) *
        ∏ j : Fin k, ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + j.1, by omega⟩ := by
  obtain ⟨t, ht_li, ht⟩ := ZLattice.exists_linearIndependent_norm_eq_sublatticeSuccessiveMin Λ
  intro k; induction k with
  | zero => intro _; exact ⟨v₀, hv₀_li, hv₀_mem, by simp⟩
  | succ k ih =>
    intro hk; obtain ⟨w, hw_li, hw_mem, hw_prod⟩ := ih (Nat.le_of_succ_le hk)
    let fIdx : Fin (n + 1 + k + 1) → Fin (Module.finrank ℤ Λ) := fun r ↦ ⟨r.1, by omega⟩
    let tPre : Fin (n + 1 + k + 1) → EuclideanSpace ℝ (Fin m) := t ∘ fIdx
    have htPre_li : LinearIndependent ℝ tPre :=
      ht_li.comp fIdx (fun a b h ↦ Fin.ext (by simpa [fIdx] using congrArg Fin.val h))
    have hex : ∃ r : Fin (n + 1 + k + 1), tPre r ∉ Submodule.span ℝ (Set.range w) := by
      by_contra! hall
      have hdim_le := Submodule.finrank_mono
        (Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hall r) :
          Submodule.span ℝ (Set.range tPre) ≤ Submodule.span ℝ (Set.range w))
      rw [finrank_span_eq_card htPre_li, finrank_span_eq_card hw_li, Fintype.card_fin,
        Fintype.card_fin] at hdim_le; omega
    obtain ⟨r, hr⟩ := hex
    let w' := Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m)) w (tPre r)
    have hnorm_r : ‖tPre r‖ ≤ ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + k, by omega⟩ := by
      change ‖t (fIdx r)‖ ≤ _; rw [(ht (fIdx r)).2]
      exact ZLattice.monotone_sublatticeSuccessiveMin Λ (Fin.mk_le_mk.mpr (by omega))
    refine ⟨w', linearIndependent_snoc hw_li hr,
      Fin.lastCases (by simp [w', tPre, (ht (fIdx r)).1]) (fun i ↦ by simp [w', hw_mem i]), ?_⟩
    have hlhs_eq : ∏ i : Fin (n + 1 + k + 1), ‖w' i‖ =
        (∏ i : Fin (n + 1 + k), ‖w i‖) * ‖tPre r‖ := by rw [Fin.prod_univ_castSucc]; simp [w']
    have hrhs_eq : (∏ i : Fin (n + 1), ‖v₀ i‖) *
        ∏ j : Fin (k + 1), ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + j.1, by omega⟩ =
        ((∏ i : Fin (n + 1), ‖v₀ i‖) *
          ∏ j : Fin k, ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + j.1, by omega⟩) *
          ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + k, by omega⟩ := by
      conv_lhs => rw [Fin.prod_univ_castSucc (n := k)]
      rw [mul_assoc]; rfl
    change ∏ i : Fin (n + 1 + k + 1), ‖w' i‖ ≤ _; rw [hlhs_eq, hrhs_eq]
    exact mul_le_mul hw_prod hnorm_r (norm_nonneg _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ (ZLattice.sublatticeSuccessiveMin_pos Λ _).le))

/-- **General Hadamard–minima lower bound outside `span_ℚ Λ'`**: for any full-rank integer
sublattice `Λ ≤ ℤ^m` (`finrank ℤ Λ = m`), sublattice `Λ' ≤ Λ` of rank `n < m` with `ℤ`-basis `B'`,
and `u ∈ Λ \ span_ℚ Λ'`,
`Vol(Λ) / ((∏ i, ‖B' i‖) * ∏_{j < m - (n + 1)} λ_{n + 1 + j}(Λ)) ≤ ‖u‖`. -/
theorem norm_ge_sublatticeVolume_div_prod_norm_mul_prod_successiveMin {m n : ℕ}
    {Λ Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (hrankΛ : Module.finrank ℤ Λ = m)
    (hΛ' : Λ' ≤ Λ) (hnm : n < m) (B' : Module.Basis (Fin n) ℤ Λ')
    {u : EuclideanSpace ℝ (Fin m)} (huΛ : u ∈ Λ)
    (huQ : u ∉ Submodule.span ℚ (Λ' : Set (EuclideanSpace ℝ (Fin m)))) :
    ZLattice.sublatticeCovolume Λ / ((∏ i : Fin n, ‖(B' i : EuclideanSpace ℝ (Fin m))‖) *
      ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + j.1, by omega⟩) ≤
      ‖u‖ := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  have hΛ'_std : Λ' ≤ ZLattice.stdEuclideanLattice m := hΛ'.trans hΛ
  have := discreteTopology_of_le_stdEuclideanLattice hΛ'_std
  have huR : u ∉ Submodule.span ℝ (Λ' : Set (EuclideanSpace ℝ (Fin m))) := fun hu_in_R ↦
    huQ ((mem_completion_iff_ratSpan hΛ'_std).mp (mem_completion_iff.mpr ⟨hu_in_R, hΛ huΛ⟩)).1
  let b' : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ (B' i : EuclideanSpace ℝ (Fin m))
  have hb'_li : LinearIndependent ℝ b' := linearIndependent_real_of_basis B'
  have hu_not_b' : u ∉ Submodule.span ℝ (Set.range b') := fun h ↦
    huR (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (B' i).2) h)
  let v₀ := Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m)) b' u
  obtain ⟨w, hw_li, hw_mem, hw_prod⟩ := exists_extending_minima_basis hrankΛ hnm v₀
    (linearIndependent_snoc hb'_li hu_not_b')
    (Fin.lastCases (by simpa [v₀] using huΛ) (fun i ↦ by simp [v₀, b', hΛ' (B' i).2]))
    (m - (n + 1)) le_rfl
  let eFin : Fin m ≃ Fin (n + 1 + (m - (n + 1))) := finCongr (Nat.add_sub_of_le hnm).symm
  let wM : Fin m → EuclideanSpace ℝ (Fin m) := w ∘ eFin
  have hwM_li_Z : LinearIndependent ℤ wM := Fintype.linearIndependent_iff.mpr fun g hg i ↦
    Int.cast_injective (α := ℝ) <| by
      simpa using Fintype.linearIndependent_iff.mp (hw_li.comp eFin eFin.injective)
        (fun j ↦ (g j : ℝ)) (by simpa [Int.cast_smul_eq_zsmul, wM] using hg) i
  let Ω : Submodule ℤ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℤ (Set.range wM)
  have hΩ_le : Ω ≤ Λ := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hw_mem (eFin i))
  have := discreteTopology_of_le_stdEuclideanLattice (hΩ_le.trans hΛ)
  let BΩ : Module.Basis (Fin m) ℤ Ω := Module.Basis.span hwM_li_Z
  have hvol_le : ZLattice.sublatticeCovolume Λ ≤ ∏ i : Fin m, ‖wM i‖ :=
    (ZLattice.sublatticeCovolume_le_of_le_same_rank hΩ_le
      (by rw [Module.finrank_eq_card_basis BΩ, Fintype.card_fin, hrankΛ])).trans <|
      (ZLattice.sublatticeCovolume_le_prod_norm Ω BΩ).trans_eq <| Finset.prod_congr rfl fun i _ ↦ by
        rw [congrArg Subtype.val (Module.Basis.span_apply hwM_li_Z i)]
  have hv₀_prod : ∏ i : Fin (n + 1), ‖v₀ i‖ = (∏ i : Fin n, ‖b' i‖) * ‖u‖ := by
    rw [Fin.prod_univ_castSucc]; simp [v₀]
  rw [div_le_iff₀ (mul_pos (Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hb'_li.ne_zero i))
    (Finset.prod_pos fun j _ ↦ ZLattice.sublatticeSuccessiveMin_pos Λ _))]
  calc ZLattice.sublatticeCovolume Λ
      ≤ ∏ i : Fin (n + 1 + (m - (n + 1))), ‖w i‖ :=
        hvol_le.trans_eq (Equiv.prod_comp eFin (fun i ↦ ‖w i‖))
    _ ≤ ((∏ i : Fin n, ‖b' i‖) * ‖u‖) *
          ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + j.1, by omega⟩ :=
        hv₀_prod ▸ hw_prod
    _ = ‖u‖ * ((∏ i : Fin n, ‖b' i‖) *
          ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + j.1, by omega⟩) :=
        by ring

/-- Variant of `norm_ge_sublatticeVolume_div_prod_norm_mul_prod_successiveMin` for
`u ∉ completion Λ'`. -/
theorem norm_ge_sublatticeVolume_div_prod_norm_mul_prod_successiveMin_of_not_mem_completion
    {m n : ℕ} {Λ Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (hrankΛ : Module.finrank ℤ Λ = m)
    (hΛ' : Λ' ≤ Λ) (hnm : n < m) (B' : Module.Basis (Fin n) ℤ Λ')
    {u : EuclideanSpace ℝ (Fin m)} (huΛ : u ∈ Λ) (huComp : u ∉ completion Λ') :
    ZLattice.sublatticeCovolume Λ / ((∏ i : Fin n, ‖(B' i : EuclideanSpace ℝ (Fin m))‖) *
      ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + j.1, by omega⟩) ≤
      ‖u‖ :=
  norm_ge_sublatticeVolume_div_prod_norm_mul_prod_successiveMin hΛ hrankΛ hΛ' hnm B' huΛ
    (fun huQ ↦ huComp ((mem_completion_iff_ratSpan (hΛ'.trans hΛ)).mpr ⟨huQ, hΛ huΛ⟩))

/-- **Size lower bound outside `span_ℚ L` in `M_N` (Algorithm II)**: for any valid HLP instance
`IsHLPInstance μ r n N L M` with `N ≠ 0` and any `u ∈ M_N \ span_ℚ L`,
`(1 / μ^n) * (Vol(L_N) / ∏_{j < m - (n + 1)} λ_{n + 1 + j}(M_N)) ≤ ‖u‖`. -/
theorem norm_ge_of_mem_congruenceLattice_sdiff_ratSpan {m r n : ℕ} {μ : ℝ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hI : IsHLPInstance μ r n N L M) (hN : N ≠ 0)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ congruenceLattice N M)
    (huQ : u ∉ Submodule.span ℚ (L : Set (EuclideanSpace ℝ (Fin m)))) :
    (1 / μ ^ n) * (ZLattice.sublatticeCovolume (congruenceLattice N L) /
      ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
        ⟨n + 1 + j.1, by rw [finrank_congruenceLattice hN M]; omega⟩) ≤ ‖u‖ := by
  obtain ⟨hμ1, hr1, hrn, hnm_le, hsmall, hrankL, hM, -, hML⟩ := isHLPInstance_iff.mp hI
  have hL_std : L ≤ ZLattice.stdEuclideanLattice m := hsmall.le_stdEuclideanLattice
  have := discreteTopology_of_le_stdEuclideanLattice hL_std
  rcases eq_or_lt_of_le hnm_le with rfl | hnm
  · have htop : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_realSpan_eq_finrank L, hrankL, finrank_euclideanSpace_fin])
    exact False.elim <| huQ ((mem_completion_iff_ratSpan hL_std).mp (mem_completion_iff.mpr
      ⟨htop.symm ▸ Submodule.mem_top, congruenceLattice_le_stdEuclideanLattice N M hu⟩)).1
  · obtain ⟨-, -, -, B', hB'⟩ := (isMuSmall_iff_of_finrank_eq hrankL).mp hsmall
    have hMN_le_LN := congruenceLattice_le_congruenceLattice_of_sublatticeModN hM hML
    have hbase := norm_ge_sublatticeVolume_div_prod_norm_mul_prod_successiveMin
      (congruenceLattice_le_stdEuclideanLattice N L) (finrank_congruenceLattice hN L)
      (le_congruenceLattice N hL_std) hnm B' (hMN_le_LN hu) huQ
    have hprod_B : ∏ i : Fin n, ‖(B' i : EuclideanSpace ℝ (Fin m))‖ ≤ μ ^ n :=
      (prod_norm_le_basisSize_pow (fun i ↦ (B' i : EuclideanSpace ℝ (Fin m)))).trans
        (pow_le_pow_left₀ (basisSize_nonneg _) hB' n)
    have hprod_B_pos : 0 < ∏ i : Fin n, ‖(B' i : EuclideanSpace ℝ (Fin m))‖ :=
      Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr ((linearIndependent_real_of_basis B').ne_zero i)
    have hprod_min_le : (∏ j : Fin (m - (n + 1)),
        ZLattice.sublatticeSuccessiveMin (congruenceLattice N L)
          ⟨n + 1 + j.1, by rw [finrank_congruenceLattice hN L]; omega⟩) ≤
        ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
          ⟨n + 1 + j.1, by rw [finrank_congruenceLattice hN M]; omega⟩ :=
      Finset.prod_le_prod₀ (fun j _ ↦ (ZLattice.sublatticeSuccessiveMin_pos _ _).le) fun j _ ↦
        ZLattice.sublatticeSuccessiveMin_le_of_le hMN_le_LN
          ⟨n + 1 + j.1, by rw [finrank_congruenceLattice hN M]; omega⟩
          (by rw [finrank_congruenceLattice hN L]; dsimp only; omega)
    have hprod_LN_pos : 0 < ∏ j : Fin (m - (n + 1)),
        ZLattice.sublatticeSuccessiveMin (congruenceLattice N L)
          ⟨n + 1 + j.1, by rw [finrank_congruenceLattice hN L]; omega⟩ :=
      Finset.prod_pos fun j _ ↦ ZLattice.sublatticeSuccessiveMin_pos _ _
    rw [one_div_mul_eq_div, div_div, mul_comm _ (μ ^ n)]
    exact (div_le_div_of_nonneg_left (ZLattice.sublatticeCovolume_pos _).le
      (mul_pos hprod_B_pos hprod_LN_pos)
      (mul_le_mul hprod_B hprod_min_le hprod_LN_pos.le (by positivity))).trans hbase

/-- Equivalent formulation of `norm_ge_of_mem_congruenceLattice_sdiff_ratSpan` for
`u ∈ congruenceLattice N M` with `u ∉ completion L`. -/
theorem norm_ge_of_mem_congruenceLattice_sdiff_completion {m r n : ℕ} {μ : ℝ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hI : IsHLPInstance μ r n N L M) (hN : N ≠ 0)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ congruenceLattice N M) (huComp : u ∉ completion L) :
    (1 / μ ^ n) * (ZLattice.sublatticeCovolume (congruenceLattice N L) /
      ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
        ⟨n + 1 + j.1, by rw [finrank_congruenceLattice hN M]; omega⟩) ≤ ‖u‖ :=
  norm_ge_of_mem_congruenceLattice_sdiff_ratSpan hI hN hu fun huQ ↦
    huComp ((mem_completion_iff_ratSpan
      (isHLPInstance_iff.mp hI).2.2.2.2.1.le_stdEuclideanLattice).mpr
      ⟨huQ, congruenceLattice_le_stdEuclideanLattice N M hu⟩)

/-- Sublattice `N_II = span_ℤ {u_k | k < n}` constructed in Step (3) of Algorithm II. -/
noncomputable def algoIISublattice {m ℓ : ℕ} (n : ℕ)
    (u : Fin ℓ → EuclideanSpace ℝ (Fin m)) : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℤ {v | ∃ k : Fin ℓ, k.1 < n ∧ v = u k}

lemma algoIISublattice_def {m ℓ : ℕ} (n : ℕ) (u : Fin ℓ → EuclideanSpace ℝ (Fin m)) :
    algoIISublattice n u = Submodule.span ℤ {v | ∃ k : Fin ℓ, k.1 < n ∧ v = u k} := by rfl

@[simp, grind =]
theorem algoIISublattice_eq_span_range {m ℓ : ℕ} (n : ℕ) (hℓ : n ≤ ℓ)
    (u : Fin ℓ → EuclideanSpace ℝ (Fin m)) :
    algoIISublattice n u =
      Submodule.span ℤ (Set.range fun i : Fin n ↦ u (Fin.castLE hℓ i)) := by
  rw [algoIISublattice_def]; congr 1; ext v
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k.1, hk⟩, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨Fin.castLE hℓ i, i.2, h.symm⟩⟩

/-- If the first `n` vectors of a `ℤ`-linearly independent tuple `u` lie in `completion L` where
`L ≤ ℤ^m` has rank `n`, then `completion (algoIISublattice n u) = completion L`. -/
theorem completion_algoIISublattice_eq_completion_of_mem {m ℓ n : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : L ≤ ZLattice.stdEuclideanLattice m)
    (hrankL : Module.finrank ℤ L = n) (hℓ : n ≤ ℓ)
    {u : Fin ℓ → EuclideanSpace ℝ (Fin m)} (hli : LinearIndependent ℤ u)
    (hmem : ∀ k : Fin ℓ, k.1 < n → u k ∈ completion L) :
    completion (algoIISublattice n u) = completion L := by
  have hsub_li : LinearIndependent ℤ (fun i : Fin n ↦ u (Fin.castLE hℓ i)) :=
    hli.comp (Fin.castLE hℓ) (Fin.castLE_injective hℓ)
  refine completion_eq_of_le_completion_of_finrank_eq hL
    (by rw [algoIISublattice_eq_span_range n hℓ u, Submodule.span_le]
        rintro _ ⟨i, rfl⟩; exact hmem (Fin.castLE hℓ i) i.2)
    (by rw [algoIISublattice_eq_span_range n hℓ u,
          Module.finrank_eq_card_basis (Module.Basis.span hsub_li), Fintype.card_fin, hrankL])

/-- **Soundness of Algorithm II**: on any valid HLP instance `IsHLPInstance μ r n N L M` with
`n < m`, `N ≠ 0`, and `n ≤ ℓ`, if `u : Module.Basis (Fin ℓ) ℤ (M_N)` is norm-monotone and its
`n`-th vector has norm strictly below the bound of `norm_ge_of_mem_congruenceLattice_sdiff_ratSpan`,
then `\overline{algoIISublattice n u} = \overline{L}`. -/
theorem completion_algoIISublattice_eq_completion {m ℓ r n : ℕ} {μ : ℝ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hI : IsHLPInstance μ r n N L M)
    (hmn : n < m) (hN : N ≠ 0) (hℓ : n ≤ ℓ) (u : Module.Basis (Fin ℓ) ℤ (congruenceLattice N M))
    (hmono : Monotone (fun k : Fin ℓ ↦ ‖(u k : EuclideanSpace ℝ (Fin m))‖))
    (hshort : ‖(u ⟨n - 1, by
        have := (isHLPInstance_iff.mp hI).2.1; have := (isHLPInstance_iff.mp hI).2.2.1; omega⟩ :
        EuclideanSpace ℝ (Fin m))‖ <
      (1 / μ ^ n) * (ZLattice.sublatticeCovolume (congruenceLattice N L) /
        ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
          ⟨n + 1 + j.1, by rw [finrank_congruenceLattice hN M]; omega⟩)) :
    completion (algoIISublattice n (fun k ↦ (u k : EuclideanSpace ℝ (Fin m)))) = completion L := by
  obtain ⟨-, hr1, hrn, -, hsmall, hrankL, -, -, -⟩ := isHLPInstance_iff.mp hI
  refine completion_algoIISublattice_eq_completion_of_mem hsmall.le_stdEuclideanLattice hrankL hℓ
    (u.linearIndependent.map' (congruenceLattice N M).subtype (congruenceLattice N M).ker_subtype)
    fun k hk ↦ ?_
  by_contra hnot
  have hge := norm_ge_of_mem_congruenceLattice_sdiff_completion hI hN (u k).2 hnot
  have hle_last := hmono (show k ≤ ⟨n - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
  linarith

/-- **HLP solution guarantee for Algorithm II**: under `completion_algoIISublattice_eq_completion`,
every `ℤ`-basis `b` of `completion (algoIISublattice n u)` satisfies `IsHLPSolution μ N M L`. -/
theorem isHLPSolution_of_algoIISublattice {m ℓ r n : ℕ} {μ : ℝ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hI : IsHLPInstance μ r n N L M)
    (hmn : n < m) (hN : N ≠ 0) (hℓ : n ≤ ℓ) (u : Module.Basis (Fin ℓ) ℤ (congruenceLattice N M))
    (hmono : Monotone (fun k : Fin ℓ ↦ ‖(u k : EuclideanSpace ℝ (Fin m))‖))
    (hshort : ‖(u ⟨n - 1, by
        have := (isHLPInstance_iff.mp hI).2.1; have := (isHLPInstance_iff.mp hI).2.2.1; omega⟩ :
        EuclideanSpace ℝ (Fin m))‖ <
      (1 / μ ^ n) * (ZLattice.sublatticeCovolume (congruenceLattice N L) /
        ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
          ⟨n + 1 + j.1, by rw [finrank_congruenceLattice hN M]; omega⟩))
    (b : Module.Basis (Fin n) ℤ
      (completion (algoIISublattice n (fun k ↦ (u k : EuclideanSpace ℝ (Fin m)))))) :
    IsHLPSolution μ N M L (fun i ↦ (b i : EuclideanSpace ℝ (Fin m))) := by
  obtain ⟨-, -, -, -, hsmall, hrankL, -, -, hML⟩ := isHLPInstance_iff.mp hI
  let bComp := b.map (LinearEquiv.ofEq _ _
    (completion_algoIISublattice_eq_completion hI hmn hN hℓ u hmono hshort))
  simpa [bComp] using (isHLPCandidate_iff.mpr ⟨hsmall, hrankL, hML⟩).isHLPSolution_of_basis bComp

/-! ### Transference relation between Algorithms I and II -/

/-- **Banaszczyk's Euclidean transference bound** on `sublatticeSuccessiveMin`: for every full-rank
discrete `ℤ`-lattice `Λ` in `EuclideanSpace ℝ (Fin m)` and index `j : Fin m`,
`1 ≤ λ_j(Λ) * λ_{m - 1 - j}(Λ^∨) ≤ m`. -/
theorem transference_euclidean {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (j : Fin m) :
    1 ≤ ZLattice.sublatticeSuccessiveMin Λ
          ⟨j.1, by rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]; exact j.2⟩ *
        ZLattice.sublatticeSuccessiveMin (ZLattice.dual Λ)
          ⟨m - 1 - j.1, by
            rw [ZLattice.rank ℝ (ZLattice.dual Λ), finrank_euclideanSpace_fin]; omega⟩ ∧
      ZLattice.sublatticeSuccessiveMin Λ
          ⟨j.1, by rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]; exact j.2⟩ *
        ZLattice.sublatticeSuccessiveMin (ZLattice.dual Λ)
          ⟨m - 1 - j.1, by
            rw [ZLattice.rank ℝ (ZLattice.dual Λ), finrank_euclideanSpace_fin]; omega⟩ ≤ m := by
  let jE : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨j.1, by rw [finrank_euclideanSpace_fin]; exact j.2⟩
  have hrev : (jE.rev : ℕ) = m - 1 - j.1 := by simp [Fin.rev, jE]; omega
  rw [ZLattice.sublatticeSuccessiveMin_eq_successiveMin Λ (j := jE) _ rfl,
    ZLattice.sublatticeSuccessiveMin_eq_successiveMin (ZLattice.dual Λ) (j := jE.rev) _ hrev.symm]
  exact ZLattice.banaszczyk_transference_euclideanUnitBall Λ jE

/-- **Scaled `N`-duality transference bound**: for every `N ≠ 0`, `M ≤ ℝ^m`, and `j : Fin m`,
`|N| ≤ λ_j(M^{⊥_N}) * λ_{m - 1 - j}(M_N) ≤ m * |N|`. -/
theorem transference_orthoLatticeModN_congruenceLattice {m : ℕ} {N : ℤ} (hN : N ≠ 0)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (j : Fin m) :
    |(N : ℝ)| ≤ ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
          ⟨j.1, by rw [finrank_orthoLatticeModN hN M]; exact j.2⟩ *
        ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
          ⟨m - 1 - j.1, by rw [finrank_congruenceLattice hN M]; omega⟩ ∧
      ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
          ⟨j.1, by rw [finrank_orthoLatticeModN hN M]; exact j.2⟩ *
        ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
          ⟨m - 1 - j.1, by rw [finrank_congruenceLattice hN M]; omega⟩ ≤ m * |(N : ℝ)| := by
  have := isZLattice_orthoLatticeModN hN M
  have := isZLattice_congruenceLattice hN M
  have hpos : (0 : ℝ) < |(N : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hN)
  have hsmul_abs : congruenceLattice N M = |(N : ℝ)| • ZLattice.dual (orthoLatticeModN N M) := by
    rw [congruenceLattice_eq_smul_dual hN M]
    rcases lt_or_gt_of_ne (Int.cast_ne_zero (α := ℝ).mpr hN) with hneg | hpos'
    · rw [abs_of_neg hneg, neg_smul_submodule]
    · rw [abs_of_pos hpos']
  let jE : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨j.1, by rw [finrank_euclideanSpace_fin]; exact j.2⟩
  have hrev : (jE.rev : ℕ) = m - 1 - j.1 := by simp [Fin.rev, jE]; omega
  have hscale : ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
      ⟨m - 1 - j.1, by rw [finrank_congruenceLattice hN M]; omega⟩ =
      |(N : ℝ)| * ZLattice.sublatticeSuccessiveMin (ZLattice.dual (orthoLatticeModN N M))
        ⟨m - 1 - j.1, by
          rw [ZLattice.rank ℝ (ZLattice.dual (orthoLatticeModN N M)),
            finrank_euclideanSpace_fin]; omega⟩ := by
    rw [ZLattice.sublatticeSuccessiveMin_eq_successiveMin (congruenceLattice N M) _ hrev.symm,
      ZLattice.sublatticeSuccessiveMin_eq_successiveMin
        (ZLattice.dual (orthoLatticeModN N M)) _ hrev.symm,
      hsmul_abs, ZLattice.successiveMin_smul_lattice _ _ hpos jE.rev]
  obtain ⟨hlo, hhi⟩ := transference_euclidean (orthoLatticeModN N M) j
  rw [hscale]; exact ⟨by nlinarith, by nlinarith⟩

private lemma prod_prefix_successiveMin_le_of_scaled_transference {m k : ℕ} (hkm : k ≤ m)
    {s : ℝ} (hs : 0 < s) (A B : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology A] [IsZLattice ℝ A] [DiscreteTopology B] [IsZLattice ℝ B]
    (htrans : ∀ j : Fin m,
      s ≤ ZLattice.sublatticeSuccessiveMin A
            ⟨j.1, by rw [ZLattice.rank ℝ A, finrank_euclideanSpace_fin]; exact j.2⟩ *
          ZLattice.sublatticeSuccessiveMin B
            ⟨m - 1 - j.1, by rw [ZLattice.rank ℝ B, finrank_euclideanSpace_fin]; omega⟩) :
    ∏ j : Fin (m - k), ZLattice.sublatticeSuccessiveMin A
        ⟨j.1, by rw [ZLattice.rank ℝ A, finrank_euclideanSpace_fin]; omega⟩ ≤
      (ZLattice.hermiteConstant m) ^ ((m : ℝ) / 2) * (ZLattice.sublatticeCovolume A / s ^ k) *
        ∏ i : Fin k, ZLattice.sublatticeSuccessiveMin B
          ⟨i.1, by rw [ZLattice.rank ℝ B, finrank_euclideanSpace_fin]; omega⟩ := by
  have hrankA : Module.finrank ℤ A = m := by rw [ZLattice.rank ℝ A, finrank_euclideanSpace_fin]
  have hrankB : Module.finrank ℤ B = m := by rw [ZLattice.rank ℝ B, finrank_euclideanSpace_fin]
  have hmink : ∏ r : Fin (Module.finrank ℤ A), ZLattice.sublatticeSuccessiveMin A r ≤
      (ZLattice.hermiteConstant m) ^ ((m : ℝ) / 2) * ZLattice.sublatticeCovolume A := by
    simpa [hrankA] using ZLattice.prod_sublatticeSuccessiveMin_le_hermiteConstant A
  let eSplit : Fin (m - k) ⊕ Fin k ≃ Fin (Module.finrank ℤ A) :=
    finSumFinEquiv.trans (finCongr ((Nat.sub_add_cancel hkm).trans hrankA.symm))
  have hsplit : (∏ j : Fin (m - k), ZLattice.sublatticeSuccessiveMin A ⟨j.1, by omega⟩) *
      (∏ r : Fin k, ZLattice.sublatticeSuccessiveMin A ⟨(m - k) + r.1, by omega⟩) =
      ∏ r : Fin (Module.finrank ℤ A), ZLattice.sublatticeSuccessiveMin A r := by
    rw [← Equiv.prod_comp eSplit (ZLattice.sublatticeSuccessiveMin A), Fintype.prod_sum_type]; rfl
  have hrev_prod : ∏ i : Fin k, ZLattice.sublatticeSuccessiveMin A ⟨m - 1 - i.1, by omega⟩ =
      ∏ r : Fin k, ZLattice.sublatticeSuccessiveMin A ⟨(m - k) + r.1, by omega⟩ := by
    rw [← Equiv.prod_comp Fin.revPerm
      (fun r : Fin k ↦ ZLattice.sublatticeSuccessiveMin A ⟨(m - k) + r.1, by omega⟩)]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ext; simp [Fin.rev]; omega
  have hlower : s ^ k ≤
      (∏ r : Fin k, ZLattice.sublatticeSuccessiveMin A ⟨(m - k) + r.1, by omega⟩) *
        ∏ i : Fin k, ZLattice.sublatticeSuccessiveMin B ⟨i.1, by omega⟩ := by
    rw [← hrev_prod, ← Finset.prod_mul_distrib, show s ^ k = ∏ _i : Fin k, s by simp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hs.le) fun i _ ↦ ?_
    have ht := htrans ⟨m - 1 - i.1, by omega⟩
    have hfin : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin (Module.finrank ℤ B)) =
        ⟨i.1, by omega⟩ := Fin.ext (by dsimp only; omega)
    simpa [hfin] using ht
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs k)]
  calc (∏ j : Fin (m - k), ZLattice.sublatticeSuccessiveMin A ⟨j.1, by omega⟩) * s ^ k
      ≤ (∏ j : Fin (m - k), ZLattice.sublatticeSuccessiveMin A ⟨j.1, by omega⟩) *
          ((∏ r : Fin k, ZLattice.sublatticeSuccessiveMin A ⟨(m - k) + r.1, by omega⟩) *
            ∏ i : Fin k, ZLattice.sublatticeSuccessiveMin B ⟨i.1, by omega⟩) :=
        mul_le_mul_of_nonneg_left hlower
          (Finset.prod_nonneg fun _ _ ↦ (ZLattice.sublatticeSuccessiveMin_pos A _).le)
    _ = (∏ r : Fin (Module.finrank ℤ A), ZLattice.sublatticeSuccessiveMin A r) *
          ∏ i : Fin k, ZLattice.sublatticeSuccessiveMin B ⟨i.1, by omega⟩ := by
        rw [← mul_assoc, hsplit]
    _ ≤ ((ZLattice.hermiteConstant m) ^ ((m : ℝ) / 2) * ZLattice.sublatticeCovolume A) *
          ∏ i : Fin k, ZLattice.sublatticeSuccessiveMin B ⟨i.1, by omega⟩ :=
        mul_le_mul_of_nonneg_right hmink
          (Finset.prod_nonneg fun _ _ ↦ (ZLattice.sublatticeSuccessiveMin_pos B _).le)

/-- **Prefix successive-minima transference bound (a)** for `N ≠ 0`:
`∏_{j < m - n} λ_j(M^{⊥_N}) ≤ γ_m^{m/2} * (Vol(M^{⊥_N}) / |N|^n) * ∏_{j < n} λ_j(M_N)`. -/
theorem prod_sublatticeSuccessiveMin_orthoLatticeModN_le_abs {m n : ℕ} (hnm : n ≤ m)
    {N : ℤ} (hN : N ≠ 0) (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    ∏ j : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
        ⟨j.1, by rw [finrank_orthoLatticeModN hN M]; omega⟩ ≤
      (ZLattice.hermiteConstant m) ^ ((m : ℝ) / 2) *
        (ZLattice.sublatticeCovolume (orthoLatticeModN N M) / |(N : ℝ)| ^ n) *
        ∏ i : Fin n, ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
          ⟨i.1, by rw [finrank_congruenceLattice hN M]; omega⟩ := by
  have := isZLattice_orthoLatticeModN hN M; have := isZLattice_congruenceLattice hN M
  exact prod_prefix_successiveMin_le_of_scaled_transference hnm
    (abs_pos.mpr (Int.cast_ne_zero.mpr hN)) (orthoLatticeModN N M) (congruenceLattice N M)
    fun j ↦ (transference_orthoLatticeModN_congruenceLattice hN M j).1

/-- **Prefix successive-minima transference bound (b)** for `N ≠ 0`:
`∏_{j < n} λ_j(M_N) ≤ γ_m^{m/2} * (Vol(M_N) / |N|^{m - n}) * ∏_{j < m - n} λ_j(M^{⊥_N})`. -/
theorem prod_sublatticeSuccessiveMin_congruenceLattice_le_abs {m n : ℕ} (hnm : n ≤ m)
    {N : ℤ} (hN : N ≠ 0) (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    ∏ j : Fin n, ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
        ⟨j.1, by rw [finrank_congruenceLattice hN M]; omega⟩ ≤
      (ZLattice.hermiteConstant m) ^ ((m : ℝ) / 2) *
        (ZLattice.sublatticeCovolume (congruenceLattice N M) / |(N : ℝ)| ^ (m - n)) *
        ∏ i : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
          ⟨i.1, by rw [finrank_orthoLatticeModN hN M]; omega⟩ := by
  have := isZLattice_orthoLatticeModN hN M; have := isZLattice_congruenceLattice hN M
  let eN : Fin n ≃ Fin (m - (m - n)) := finCongr (Nat.sub_sub_self hnm).symm
  have hbound := prod_prefix_successiveMin_le_of_scaled_transference (Nat.sub_le m n)
    (abs_pos.mpr (Int.cast_ne_zero.mpr hN)) (congruenceLattice N M) (orthoLatticeModN N M)
    fun j ↦ by
      have := j.isLt
      have ht := (transference_orthoLatticeModN_congruenceLattice hN M ⟨m - 1 - j.1, by omega⟩).1
      rw [mul_comm] at ht
      have hfin : (⟨m - 1 - (m - 1 - j.1), by rw [finrank_congruenceLattice hN M]; omega⟩ :
          Fin (Module.finrank ℤ (congruenceLattice N M))) =
          ⟨j.1, by rw [finrank_congruenceLattice hN M]; omega⟩ := Fin.ext (by dsimp only; omega)
      simpa [hfin] using ht
  exact (show _ = ∏ j : Fin (m - (m - n)), ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
      ⟨j.1, by rw [ZLattice.rank ℝ (congruenceLattice N M), finrank_euclideanSpace_fin]; omega⟩ by
    rw [← Equiv.prod_comp eN]; exact Finset.prod_congr rfl fun j _ ↦ by congr 1).trans_le hbound

/-- **Prefix successive-minima transference bound (a)** for `0 < N`:
`∏_{j < m - n} λ_j(M^{⊥_N}) ≤ γ_m^{m/2} * (Vol(M^{⊥_N}) / N^n) * ∏_{j < n} λ_j(M_N)`. -/
theorem prod_sublatticeSuccessiveMin_orthoLatticeModN_le {m n : ℕ} (hnm : n ≤ m)
    {N : ℤ} (hN : 0 < N) (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    ∏ j : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
        ⟨j.1, by rw [finrank_orthoLatticeModN hN.ne' M]; omega⟩ ≤
      (ZLattice.hermiteConstant m) ^ ((m : ℝ) / 2) *
        (ZLattice.sublatticeCovolume (orthoLatticeModN N M) / (N : ℝ) ^ n) *
        ∏ i : Fin n, ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
          ⟨i.1, by rw [finrank_congruenceLattice hN.ne' M]; omega⟩ := by
  simpa [abs_of_pos (Int.cast_pos.mpr hN)] using
    prod_sublatticeSuccessiveMin_orthoLatticeModN_le_abs hnm hN.ne' M

/-- **Prefix successive-minima transference bound (b)** for `0 < N`:
`∏_{j < n} λ_j(M_N) ≤ γ_m^{m/2} * (Vol(M_N) / N^{m - n}) * ∏_{j < m - n} λ_j(M^{⊥_N})`. -/
theorem prod_sublatticeSuccessiveMin_congruenceLattice_le {m n : ℕ} (hnm : n ≤ m)
    {N : ℤ} (hN : 0 < N) (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    ∏ j : Fin n, ZLattice.sublatticeSuccessiveMin (congruenceLattice N M)
        ⟨j.1, by rw [finrank_congruenceLattice hN.ne' M]; omega⟩ ≤
      (ZLattice.hermiteConstant m) ^ ((m : ℝ) / 2) *
        (ZLattice.sublatticeCovolume (congruenceLattice N M) / (N : ℝ) ^ (m - n)) *
        ∏ i : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
          ⟨i.1, by rw [finrank_orthoLatticeModN hN.ne' M]; omega⟩ := by
  simpa [abs_of_pos (Int.cast_pos.mpr hN)] using
    prod_sublatticeSuccessiveMin_congruenceLattice_le_abs hnm hN.ne' M

end Papers.arxiv_2111_05436
