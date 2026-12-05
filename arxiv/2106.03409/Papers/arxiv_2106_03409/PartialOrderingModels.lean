module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Florentin Olariu, Cristian
   Frasinaru, "Improving Lower Bounds for Equitable Chromatic Number", arXiv:2106.03409,
   https://arxiv.org/abs/2106.03409. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2106_03409.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-Ordering Integer and Linear Programming Models for Equitable Coloring
Formalization of Sections 3.1, 3.2, and 3.3 of Olariu and Frăsinaru
(*Improving Lower Bounds for Equitable Chromatic Number*, `arXiv:2106.03409v1`):
* **Section 3.1 (`(11)`–`(17)`)**: threshold characterizations for `PartialOrderBaseSol`,
  `partialOrderBaseSolEquivColoring`, and `PartialOrderGCPSol` (`(16)`, objective `1 + ∑ i, y i q`)
  attaining `χ(G)` when `G.Colorable k`.
* **Section 3.2 (`(18)`–`(25)`, `(23')`–`(24'')`)**: `lemma1_colorClass_card` (Lemma 1),
  `M1PSol.toReducedSol`, and `Nonempty (M1PSol G p hp) ↔ Nonempty (M1PReducedSol G p hp) ↔
  G.EquitablyColorable p`.
* **Section 3.3 (`(26)`–`(33)`)**: soundness and attainment for `M1Sol` (`lemma2_m1_bigM_valid`,
  Lemma 2), continuous LP relaxation embedding `M1Sol.toRelaxed`, and
  `maxEquitableClassCard_le_floor_of_m1_relaxed_ub`.
## Source correspondence & formalization notes
Corresponds to `tr-template_olariu.tex`, Section 3
(`\ref{section:LPpartial}`): Section 3.1 (`(11)`–`(17)`), Section 3.2 (Lemma 1, `(M1P)`, `(M1P')`,
`(18)`–`(25)`, `(23')`–`(24'')`), and Section 3.3 (`(M1)`, Lemma 2, `(26)`–`(33)`).
In `(19)` of `(M1P)`, the source prints $y_{k, v} = 0$ where the color upper index is $p$; this is
formalized with the intended index $p - 1$ in `Fin p`.
-/
public section
namespace Papers.arxiv_2106_03409
open scoped Finset
open SimpleGraph

/-! ### Section 3.1: Partial-Ordering Model for Graph Coloring -/
section PartialOrderingBase
namespace PartialOrderBaseSol
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k}
theorem y_nonneg (sol : PartialOrderBaseSol G k hk) (i : Fin k) (v : V) :
    0 ≤ sol.y i v := by rcases sol.y_bin i v with h | h <;> omega
theorem y_le_one (sol : PartialOrderBaseSol G k hk) (i : Fin k) (v : V) :
    sol.y i v ≤ 1 := by rcases sol.y_bin i v with h | h <;> omega
theorem z_nonneg (sol : PartialOrderBaseSol G k hk) (v : V) (i : Fin k) :
    0 ≤ sol.z v i := by rcases sol.z_bin v i with h | h <;> omega
theorem z_le_one (sol : PartialOrderBaseSol G k hk) (v : V) (i : Fin k) :
    sol.z v i ≤ 1 := by rcases sol.z_bin v i with h | h <;> omega

/-- Monotonicity of `y · v`: if `i ≤ j` in `Fin k`, then `sol.y j v ≤ sol.y i v`. -/
theorem y_anti (sol : PartialOrderBaseSol G k hk) (v : V) {i j : Fin k} (hij : i ≤ j) :
    sol.y j v ≤ sol.y i v := by
  obtain ⟨a, ha⟩ := i; obtain ⟨b, hb⟩ := j; change a ≤ b at hij
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hij; exact le_rfl
  | succ b ih =>
    rcases Nat.of_le_succ hij with hab | rfl
    · have := sol.order3 v b hb
      exact (by linarith : sol.y ⟨b + 1, hb⟩ v ≤ sol.y ⟨b, Nat.lt_of_succ_lt hb⟩ v).trans
        (ih (Nat.lt_of_succ_lt hb) hab)
    · exact le_rfl

/-- The 0-based color index of vertex `v`, defined as the number of `1`-entries in `sol.y · v`. -/
@[expose] def colorIdx (sol : PartialOrderBaseSol G k hk) (v : V) : ℕ :=
  (∑ i : Fin k, sol.y i v).toNat
theorem colorIdx_cast (sol : PartialOrderBaseSol G k hk) (v : V) :
    (sol.colorIdx v : ℤ) = ∑ i : Fin k, sol.y i v :=
  Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ ↦ sol.y_nonneg i v)
theorem colorIdx_lt (sol : PartialOrderBaseSol G k hk) (v : V) : sol.colorIdx v < k := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hdecomp := (Finset.add_sum_erase Finset.univ (fun i ↦ sol.y i v) (Finset.mem_univ last)).symm
  have hle : ∑ i : Fin k, sol.y i v ≤ ((k - 1 : ℕ) : ℤ) := by
    rw [hdecomp, sol.order2 v, zero_add]
    exact (Finset.sum_le_sum fun i _ ↦ sol.y_le_one i v).trans_eq (by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
  have hlt_sub : sol.colorIdx v ≤ k - 1 := Int.ofNat_le.mp ((sol.colorIdx_cast v).symm ▸ hle)
  omega
private lemma card_fin_filter_lt (k m : ℕ) (hmk : m ≤ k) :
    (Finset.univ.filter (fun j : Fin k ↦ j.val < m)).card = m := by
  rw [show Finset.univ.filter (fun j : Fin k ↦ j.val < m) =
      (Finset.range m).attachFin (fun _ hm ↦ by rw [Finset.mem_range] at hm; omega) by
    ext j; simp [Finset.mem_attachFin], Finset.card_attachFin, Finset.card_range]

/-- Threshold characterization of `y`: `sol.y i v = 1 ↔ i.val < sol.colorIdx v`. -/
theorem y_eq_one_iff (sol : PartialOrderBaseSol G k hk) (i : Fin k) (v : V) :
    sol.y i v = 1 ↔ i.val < sol.colorIdx v := by
  constructor
  · intro hy1
    let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ j.val < i.val + 1)
    have h1 : ((i.val + 1 : ℕ) : ℤ) = ∑ j ∈ S, sol.y j v := by
      rw [← card_fin_filter_lt k (i.val + 1) i.isLt, ← mul_one (S.card : ℤ),
        ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun j hj ↦ (le_antisymm (sol.y_le_one j v)
        (hy1 ▸ sol.y_anti v (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hj).2; omega)))).symm
    have hsum : ((i.val + 1 : ℕ) : ℤ) ≤ ∑ j : Fin k, sol.y j v :=
      h1.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun _ _ _ ↦ sol.y_nonneg _ v)
    rw [← sol.colorIdx_cast v] at hsum; exact Nat.lt_of_succ_le (Int.ofNat_le.mp hsum)
  · intro hilt; by_contra hne
    have hy0 : sol.y i v = 0 := (sol.y_bin i v).resolve_right hne
    let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ j.val < i.val)
    have hsdiff := Finset.sum_sdiff (f := fun j : Fin k ↦ sol.y j v) (Finset.subset_univ S)
    have hcompl_zero : ∑ j ∈ Finset.univ \ S, sol.y j v = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hnot : ¬ j.val < i.val := by simpa [S] using (Finset.mem_sdiff.mp hj).2
      exact le_antisymm (hy0 ▸ sol.y_anti v (Fin.le_def.mpr (not_lt.mp hnot))) (sol.y_nonneg j v)
    have hS_le : ∑ j ∈ S, sol.y j v ≤ (i.val : ℤ) :=
      (Finset.sum_le_sum fun j _ ↦ sol.y_le_one j v).trans_eq
        (by rw [Finset.sum_const, card_fin_filter_lt k i.val (le_of_lt i.isLt), nsmul_eq_mul,
          mul_one])
    have hsum : ∑ j : Fin k, sol.y j v ≤ (i.val : ℤ) := by linarith
    rw [← sol.colorIdx_cast v] at hsum; exact not_le_of_gt hilt (Int.ofNat_le.mp hsum)
theorem y_eq_zero_iff (sol : PartialOrderBaseSol G k hk) (i : Fin k) (v : V) :
    sol.y i v = 0 ↔ sol.colorIdx v ≤ i.val := by
  have hy1 := sol.y_eq_one_iff i v
  rcases sol.y_bin i v with h0 | h1 <;> constructor <;> intro h <;> omega

/-- Threshold characterization of `z`: `sol.z v i = 1 ↔ sol.colorIdx v < i.val`. -/
theorem z_eq_one_iff (sol : PartialOrderBaseSol G k hk) (i : Fin k) (v : V) :
    sol.z v i = 1 ↔ sol.colorIdx v < i.val := by
  obtain ⟨m, hm⟩ := i
  cases m with
  | zero => have h0 : (⟨0, hm⟩ : Fin k) = ⟨0, hk⟩ := rfl; rw [h0, sol.order1 v]; simp
  | succ m =>
    have h4 := sol.order4 v m hm; have hy0 := sol.y_eq_zero_iff ⟨m, Nat.lt_of_succ_lt hm⟩ v
    rcases sol.z_bin v ⟨m + 1, hm⟩ with hz | hz <;> constructor <;>
      intro h <;> dsimp only at * <;> omega
theorem z_eq_zero_iff (sol : PartialOrderBaseSol G k hk) (i : Fin k) (v : V) :
    sol.z v i = 0 ↔ i.val ≤ sol.colorIdx v := by
  have hz1 := sol.z_eq_one_iff i v
  rcases sol.z_bin v i with h0 | h1 <;> constructor <;> intro h <;> omega

/-- A vertex `v` is neither greater nor less than color `i` iff `i.val = sol.colorIdx v`. -/
theorem y_add_z_eq_zero_iff (sol : PartialOrderBaseSol G k hk) (i : Fin k) (v : V) :
    sol.y i v + sol.z v i = 0 ↔ i.val = sol.colorIdx v := by
  have hy0 := sol.y_nonneg i v; have hz0 := sol.z_nonneg v i
  have hyz := sol.y_eq_zero_iff i v; have hzz := sol.z_eq_zero_iff i v
  constructor
  · intro hsum; have : sol.y i v = 0 := by linarith
    have : sol.z v i = 0 := by linarith
    omega
  · intro heq; have := hyz.mpr (by omega); have := hzz.mpr (by omega); linarith

/-- The proper `Fin k`-coloring decoded from a base partial-ordering solution. -/
@[expose] def toColoring (sol : PartialOrderBaseSol G k hk) : G.Coloring (Fin k) :=
  Coloring.mk (fun v ↦ ⟨sol.colorIdx v, sol.colorIdx_lt v⟩) fun {u v} hadj heq ↦ by
    let i : Fin k := ⟨sol.colorIdx u, sol.colorIdx_lt u⟩
    have hu := (sol.y_add_z_eq_zero_iff i u).mpr rfl
    have hv := (sol.y_add_z_eq_zero_iff i v).mpr (congrArg Fin.val heq)
    have h8 := sol.order5 hadj i; linarith
@[simp] theorem toColoring_apply (sol : PartialOrderBaseSol G k hk) (v : V) :
    sol.toColoring v = ⟨sol.colorIdx v, sol.colorIdx_lt v⟩ := rfl
end PartialOrderBaseSol

/-- Encoding a proper `Fin k`-coloring as a base partial-ordering solution. -/
@[expose] def PartialOrderBaseSol.ofColoring {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (c : G.Coloring (Fin k)) : PartialOrderBaseSol G k hk where
  y i v := if i.val < (c v).val then 1 else 0; z v i := if (c v).val < i.val then 1 else 0
  y_bin i v := by split_ifs <;> simp
  z_bin v i := by split_ifs <;> simp
  order1 v := by simp
  order2 v := by have := (c v).isLt; simp only [ite_eq_right_iff]; omega
  order3 v i hi := by
    change 0 ≤ (if i < (c v).val then (1 : ℤ) else 0) - (if i + 1 < (c v).val then (1 : ℤ) else 0)
    split_ifs <;> omega
  order4 v i hi := by
    change (if i < (c v).val then (1 : ℤ) else 0) + (if (c v).val < i + 1 then (1 : ℤ) else 0) = 1
    split_ifs <;> omega
  order5 {u v} hadj i := by
    have hne : (c u).val ≠ (c v).val := fun h ↦ c.valid hadj (Fin.ext h); split_ifs <;> omega
@[simp] theorem PartialOrderBaseSol.ofColoring_toColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {hk : 1 ≤ k} (sol : PartialOrderBaseSol G k hk) : ofColoring hk sol.toColoring = sol := by
  ext i v
  · change (if i.val < sol.colorIdx v then (1 : ℤ) else 0) = sol.y i v
    split_ifs with h
    · exact ((sol.y_eq_one_iff i v).mpr h).symm
    · exact ((sol.y_eq_zero_iff i v).mpr (not_lt.mp h)).symm
  · change (if sol.colorIdx i < v.val then (1 : ℤ) else 0) = sol.z i v
    split_ifs with h
    · exact ((sol.z_eq_one_iff v i).mpr h).symm
    · exact ((sol.z_eq_zero_iff v i).mpr (not_lt.mp h)).symm
@[simp] theorem PartialOrderBaseSol.toColoring_ofColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (c : G.Coloring (Fin k)) : (ofColoring hk c).toColoring = c := by
  ext v; rw [toColoring_apply]; dsimp only
  have h1 := congrFun (congrFun (congrArg PartialOrderBaseSol.y
    (ofColoring_toColoring (ofColoring hk c))) (c v)) v
  let idx : Fin k := ⟨(ofColoring hk c).colorIdx v, (ofColoring hk c).colorIdx_lt v⟩
  have h2 := congrFun (congrFun (congrArg PartialOrderBaseSol.y
    (ofColoring_toColoring (ofColoring hk c))) idx) v
  change (if (c v).val < idx.val then (1 : ℤ) else 0) =
    (if (c v).val < (c v).val then (1 : ℤ) else 0) at h1
  change (if idx.val < idx.val then (1 : ℤ) else 0) =
    (if idx.val < (c v).val then (1 : ℤ) else 0) at h2
  dsimp only [idx] at h1 h2; split_ifs at h1 h2 <;> omega

/-- Exact equivalence between feasible base partial-ordering solutions and proper
`Fin k`-colorings (`1 ≤ k`). -/
@[expose] def partialOrderBaseSolEquivColoring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) : PartialOrderBaseSol G k hk ≃ G.Coloring (Fin k) where
  toFun := PartialOrderBaseSol.toColoring; invFun := PartialOrderBaseSol.ofColoring hk
  left_inv := PartialOrderBaseSol.ofColoring_toColoring
  right_inv := PartialOrderBaseSol.toColoring_ofColoring hk
namespace PartialOrderGCPSol
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k}
theorem gcpObj_eq_color_succ {q : V} (sol : PartialOrderGCPSol G k hk q) :
    sol.gcpObj = ((sol.toColoring q).val : ℤ) + 1 := by
  rw [gcpObj_def, PartialOrderBaseSol.toColoring_apply,
    sol.toPartialOrderBaseSol.colorIdx_cast q]
  ring

/-- Vertex `q` receives the largest color index among all vertices. -/
theorem toColoring_le_q {q : V} (sol : PartialOrderGCPSol G k hk q) (v : V) :
    (sol.toColoring v).val ≤ (sol.toColoring q).val := by
  have hy_le : ∀ i : Fin k, sol.y i v ≤ sol.y i q := fun i ↦ by
    by_cases hi : i.val + 1 < k
    · have := sol.order6 v i.val hi; linarith
    · have hi_last : i = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
        ext; dsimp only; have := i.isLt; omega
      rw [hi_last, sol.order2 v, sol.order2 q]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hy_le i
  rw [← sol.toPartialOrderBaseSol.colorIdx_cast v,
    ← sol.toPartialOrderBaseSol.colorIdx_cast q] at hsum
  exact Int.ofNat_le.mp hsum

/-- Every feasible GCP solution has objective at least `G.chromaticNumber.toNat`. -/
theorem chromaticNumber_le_gcpObj {q : V} (sol : PartialOrderGCPSol G k hk q) :
    (G.chromaticNumber.toNat : ℤ) ≤ sol.gcpObj := by
  let m : ℕ := sol.gcpObj.toNat
  have hm_eq : (m : ℤ) = sol.gcpObj := Int.toNat_of_nonneg <| by
    rw [sol.gcpObj_eq_color_succ]; exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hv_lt : ∀ v : V, (sol.toColoring v).val < m := fun v ↦
    lt_of_le_of_lt (sol.toColoring_le_q v)
      (Int.ofNat_lt.mp <| by rw [hm_eq, sol.gcpObj_eq_color_succ]; linarith)
  have hcol : G.Colorable m := ⟨Coloring.mk (fun v ↦ ⟨(sol.toColoring v).val, hv_lt v⟩)
    fun {u v} hadj heq ↦ sol.toColoring.valid hadj (Fin.ext (Fin.mk.inj heq))⟩
  rw [← hm_eq]
  exact Int.ofNat_le.mpr
    (ENat.toNat_le_toNat hcol.chromaticNumber_le (ENat.natCast_ne_top m))
end PartialOrderGCPSol

/-- Attainment of `G.chromaticNumber.toNat` by `PartialOrderGCPSol` when `G.Colorable k`
(`1 ≤ k`, `Nonempty V`). -/
theorem exists_partialOrderGCPSol_obj_eq_chromaticNumber {V : Type*} [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hcol : G.Colorable k) (q : V) :
    ∃ sol : PartialOrderGCPSol G k hk q, sol.gcpObj = (G.chromaticNumber.toNat : ℤ) := by
  let χ : ℕ := G.chromaticNumber.toNat
  have hχ_ne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top k) hcol.chromaticNumber_le
  have hχ_le_k : χ ≤ k := Nat.cast_le.mp <| by
    have h := hcol.chromaticNumber_le; rwa [← ENat.natCast_toNat hχ_ne_top] at h
  have hχ_pos : 1 ≤ χ := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_; obtain ⟨v₀⟩ := ‹Nonempty V›
    have hχ0 : G.chromaticNumber = 0 := by rw [← ENat.natCast_toNat hχ_ne_top]; simp [χ, h0]
    exact isEmpty_iff.mp (chromaticNumber_eq_zero_iff.mp hχ0) v₀
  obtain ⟨c0⟩ := chromaticNumber_le_iff_colorable.mp (le_of_eq (ENat.natCast_toNat hχ_ne_top).symm)
  let σ : Equiv.Perm (Fin χ) := Equiv.swap (c0 q) ⟨χ - 1, Nat.sub_lt hχ_pos Nat.zero_lt_one⟩
  let c : G.Coloring (Fin k) := Coloring.mk (fun v ↦ Fin.castLE hχ_le_k (σ (c0 v)))
    fun {u v} hadj heq ↦ c0.valid hadj (σ.injective (Fin.castLE_injective hχ_le_k heq))
  have hcq : (c q).val = χ - 1 := by change (Fin.castLE hχ_le_k (σ (c0 q))).val = χ - 1; simp [σ]
  have hcv : ∀ v : V, (c v).val ≤ χ - 1 := fun v ↦ by
    change (σ (c0 v)).val ≤ χ - 1; have := (σ (c0 v)).isLt; omega
  refine ⟨{ toPartialOrderBaseSol := PartialOrderBaseSol.ofColoring hk c
            order6 := fun v i hi ↦ by
              change 0 ≤ (if i < (c q).val then (1 : ℤ) else 0) -
                (if i < (c v).val then (1 : ℤ) else 0)
              have h1 := hcq; have h2 := hcv v; split_ifs <;> omega }, ?_⟩
  rw [PartialOrderGCPSol.gcpObj_eq_color_succ, PartialOrderBaseSol.toColoring_ofColoring, hcq,
    Nat.cast_sub hχ_pos, Nat.cast_one]; ring
end PartialOrderingBase

/-! ### Section 3.2: Lemma 1 and Partial-Ordering Equitable Models `(M1P)` and `(M1P')` -/
section EquitablePartialOrdering
variable {V : Type*} [Fintype V]

/-- **Lemma 1** (`\ref{lemma1}`): in any feasible base partial-ordering solution, the color `0`
class has cardinality `n - ∑ v, y 0 v`, and each color `i` (`1 ≤ i < k`) class has cardinality
`∑ v, y (i - 1) v - ∑ v, y i v`. -/
theorem lemma1_colorClass_card {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k}
    (sol : PartialOrderBaseSol G k hk) :
    (((sol.toColoring.fiber ⟨0, hk⟩).card : ℤ) =
      (Fintype.card V : ℤ) - ∑ v : V, sol.y ⟨0, hk⟩ v) ∧
    ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k),
      (((sol.toColoring.fiber ⟨i, hik⟩).card : ℤ) =
        (∑ v : V, sol.y ⟨i - 1, by omega⟩ v) - ∑ v : V, sol.y ⟨i, hik⟩ v) := by
  classical
  constructor
  · have hsum : ∑ v : V, (if v ∈ sol.toColoring.fiber ⟨0, hk⟩ then (1 : ℤ) else 0) =
        ∑ v : V, (1 - sol.y ⟨0, hk⟩ v) := Finset.sum_congr rfl fun v _ ↦ by
      by_cases hv : v ∈ sol.toColoring.fiber ⟨0, hk⟩
      · have h0 := congrArg Fin.val ((sol.toColoring.mem_fiber ⟨0, hk⟩ v).mp hv)
        rw [PartialOrderBaseSol.toColoring_apply] at h0; dsimp only at h0
        simp [hv, (sol.y_eq_zero_iff ⟨0, hk⟩ v).mpr (by change sol.colorIdx v ≤ 0; omega)]
      · have hne : sol.colorIdx v ≠ 0 :=
          fun h0 ↦ hv ((sol.toColoring.mem_fiber ⟨0, hk⟩ v).mpr (Fin.ext h0))
        simp [hv, (sol.y_eq_one_iff ⟨0, hk⟩ v).mpr (by change 0 < sol.colorIdx v; omega)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum; exact hsum
  · intro i hi1 hik
    have hsum : ∑ v : V, (if v ∈ sol.toColoring.fiber ⟨i, hik⟩ then (1 : ℤ) else 0) =
        ∑ v : V, (sol.y ⟨i - 1, by omega⟩ v - sol.y ⟨i, hik⟩ v) :=
      Finset.sum_congr rfl fun v _ ↦ by
        have hiff : v ∈ sol.toColoring.fiber ⟨i, hik⟩ ↔ sol.colorIdx v = i := by
          rw [sol.toColoring.mem_fiber, PartialOrderBaseSol.toColoring_apply, Fin.ext_iff]
        rcases lt_trichotomy (sol.colorIdx v) i with hlt | heq | hgt
        · have hnot : v ∉ sol.toColoring.fiber ⟨i, hik⟩ := fun h ↦ by have := hiff.mp h; omega
          simp [hnot, (sol.y_eq_zero_iff ⟨i - 1, by omega⟩ v).mpr (by dsimp only; omega),
            (sol.y_eq_zero_iff ⟨i, hik⟩ v).mpr (by dsimp only; omega)]
        · simp [hiff.mpr heq, (sol.y_eq_one_iff ⟨i - 1, by omega⟩ v).mpr (by dsimp only; omega),
            (sol.y_eq_zero_iff ⟨i, hik⟩ v).mpr (by dsimp only; omega)]
        · have hnot : v ∉ sol.toColoring.fiber ⟨i, hik⟩ := fun h ↦ by have := hiff.mp h; omega
          simp [hnot, (sol.y_eq_one_iff ⟨i - 1, by omega⟩ v).mpr (by dsimp only; omega),
            (sol.y_eq_one_iff ⟨i, hik⟩ v).mpr (by dsimp only; omega)]
    simp only [Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at hsum; exact hsum
private lemma m1p_elim_bounds {n p : ℕ} {s v w : ℤ} (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1)
    (hvw : v + w = 1) (heq : s - ⌈(n : ℚ) / (p : ℚ)⌉ * v - ⌊(n : ℚ) / (p : ℚ)⌋ * w = 0) :
    ⌊(n : ℚ) / (p : ℚ)⌋ ≤ s ∧ s ≤ ⌈(n : ℚ) / (p : ℚ)⌉ := by
  have hfl := Int.floor_le_ceil ((n : ℚ) / (p : ℚ))
  rcases hv with h1 | h1 <;> rcases hw with h2 | h2 <;>
    simp only [h1, h2, mul_zero, mul_one] at hvw heq ⊢ <;> constructor <;> linarith

/-- Project a solution of `(M1P)` to the reduced model `(M1P')`. -/
def M1PSol.toReducedSol {G : SimpleGraph V} {p : ℕ} {hp : 1 ≤ p} (sol : M1PSol G p hp) :
    M1PReducedSol G p hp :=
  let b := fun (i : Fin p) s (heq : s - ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ * sol.v i -
      ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ * sol.w i = 0) ↦
    m1p_elim_bounds (sol.v_bin i) (sol.w_bin i) (sol.eq_order8 i) heq
  { toPartialOrderBaseSol := sol.toPartialOrderBaseSol
    eq_23_le := fun i hi1 hip ↦ (b ⟨i, hip⟩ _ (sol.eq_order6 i hi1 hip)).2
    eq_23_ge := fun i hi1 hip ↦ (b ⟨i, hip⟩ _ (sol.eq_order6 i hi1 hip)).1
    eq_24_le := (b ⟨0, hp⟩ _ (by linarith [sol.eq_order7])).2
    eq_24_ge := (b ⟨0, hp⟩ _ (by linarith [sol.eq_order7])).1 }

/-- Feasibility of `(M1P)` is equivalent to feasibility of the reduced model `(M1P')`. -/
theorem nonempty_m1pSol_iff_nonempty_m1pReducedSol (G : SimpleGraph V) (p : ℕ) (hp : 1 ≤ p) :
    Nonempty (M1PSol G p hp) ↔ Nonempty (M1PReducedSol G p hp) := by
  refine ⟨fun ⟨sol⟩ ↦ ⟨sol.toReducedSol⟩, fun ⟨red⟩ ↦ ?_⟩
  classical
  let fl : ℤ := ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋; let cl : ℤ := ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉
  have hcl_le_fl_add : cl ≤ fl + 1 := by
    dsimp only [fl, cl]
    rw [nat_div_eq_int_floor_rat (n := Fintype.card V) hp,
      nat_ceil_div_eq_int_ceil_rat (n := Fintype.card V) hp]
    exact_mod_cast (Nat.div_le_div_right
      (by omega : Fintype.card V + p - 1 ≤ Fintype.card V + p)).trans_eq (Nat.add_div_right _ hp)
  let s : Fin p → ℤ := fun i ↦ ((red.toPartialOrderBaseSol.toColoring.fiber i).card : ℤ)
  have hs0 := (lemma1_colorClass_card red.toPartialOrderBaseSol).1
  have hsi := (lemma1_colorClass_card red.toPartialOrderBaseSol).2
  have hs_range : ∀ i : Fin p, fl ≤ s i ∧ s i ≤ cl := fun ⟨m, hm⟩ ↦ by
    cases m with
    | zero => exact ⟨by simpa [s, hs0] using red.eq_24_ge, by simpa [s, hs0] using red.eq_24_le⟩
    | succ m =>
      dsimp only [s]; rw [hsi (m + 1) (Nat.succ_pos m) hm]
      exact ⟨red.eq_23_ge (m + 1) (Nat.succ_pos m) hm, red.eq_23_le (m + 1) (Nat.succ_pos m) hm⟩
  let vVar : Fin p → ℤ := fun i ↦ if s i = cl then 1 else 0
  let wVar : Fin p → ℤ := fun i ↦ 1 - vVar i
  have hvw_eq : ∀ i : Fin p, cl * vVar i + fl * wVar i = s i := fun i ↦ by
    obtain ⟨hge, hle⟩ := hs_range i; dsimp only [vVar, wVar]
    by_cases hcl : s i = cl <;> simp only [hcl, ↓reduceIte]; · ring
    · have hfl : s i = fl := by omega
      rw [hfl]; ring
  refine ⟨{ toPartialOrderBaseSol := red.toPartialOrderBaseSol, v := vVar, w := wVar
            v_bin := fun i ↦ by dsimp only [vVar]; split_ifs <;> simp
            w_bin := fun i ↦ by dsimp only [wVar, vVar]; split_ifs <;> simp
            eq_order6 := fun i hi1 hip ↦ by
              have h := hvw_eq ⟨i, hip⟩; dsimp only [s, cl,
                fl] at h; rw [hsi i hi1 hip] at h; linarith
            eq_order7 := by
              have h := hvw_eq ⟨0, hp⟩; dsimp only [s, cl, fl] at h; rw [hs0] at h; linarith
            eq_order8 := fun i ↦ by dsimp only [wVar]; ring }⟩

/-- Feasibility of the reduced model `(M1P')` is equivalent to `G.EquitablyColorable p`
(`1 ≤ p`). -/
theorem nonempty_m1pReducedSol_iff_equitablyColorable (G : SimpleGraph V) (p : ℕ) (hp : 1 ≤ p) :
    Nonempty (M1PReducedSol G p hp) ↔ G.EquitablyColorable p := by
  classical
  have hfl := nat_div_eq_int_floor_rat (n := Fintype.card V) hp
  have hcl := nat_ceil_div_eq_int_ceil_rat (n := Fintype.card V) hp
  have hdiv_nat : (Fintype.card V + p - 1) / p ≤ Fintype.card V / p + 1 :=
    (Nat.div_le_div_right (by omega : Fintype.card V + p - 1 ≤ Fintype.card V + p)).trans_eq
      (Nat.add_div_right _ hp)
  constructor
  · rintro ⟨red⟩; refine ⟨red.toPartialOrderBaseSol.toColoring, ?_⟩
    rw [Coloring.isEquitable_iff_card_filter]
    have hbounds : ∀ i : Fin p, Fintype.card V / p ≤
        #(red.toPartialOrderBaseSol.toColoring.fiber i) ∧
        #(red.toPartialOrderBaseSol.toColoring.fiber i) ≤ (Fintype.card V + p - 1) / p := by
      have hcard := lemma1_colorClass_card red.toPartialOrderBaseSol; rintro ⟨m, hm⟩
      cases m with
      | zero =>
        have h1 := hcard.1; have hge := red.eq_24_ge; have hle := red.eq_24_le
        exact ⟨Int.ofNat_le.mp (by linarith), Int.ofNat_le.mp (by linarith)⟩
      | succ m =>
        have h1 := hcard.2 (m + 1) (Nat.succ_pos m) hm
        have hge := red.eq_23_ge (m + 1) (Nat.succ_pos m) hm
        have hle := red.eq_23_le (m + 1) (Nat.succ_pos m) hm
        exact ⟨Int.ofNat_le.mp (by linarith), Int.ofNat_le.mp (by linarith)⟩
    intro i j; have hi := hbounds i; have hj := hbounds j
    change #(red.toPartialOrderBaseSol.toColoring.fiber i) ≤
      #(red.toPartialOrderBaseSol.toColoring.fiber j) + 1; omega
  · rintro ⟨c, hc⟩
    let base : PartialOrderBaseSol G p hp := PartialOrderBaseSol.ofColoring hp c
    have hc_base : base.toColoring = c := PartialOrderBaseSol.toColoring_ofColoring hp c
    have hcard := lemma1_colorClass_card base
    have heq := Coloring.isEquitableColoring_iff_isEquitable.mpr hc
    have hbounds : ∀ i : Fin p, ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ ≤ ((c.fiber i).card : ℤ) ∧
        ((c.fiber i).card : ℤ) ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ := fun i ↦ by
      rw [hfl, hcl]
      exact ⟨Int.ofNat_le.mpr (by simpa [Coloring.fiber_def, Fintype.card_fin] using
          Coloring.card_div_le_card_filter_of_isEquitable hc i),
        Int.ofNat_le.mpr (heq.card_fiber_le_ceil_div hp i)⟩
    refine ⟨{ toPartialOrderBaseSol := base
              eq_23_le := fun i hi1 hip ↦ by
                have h := hcard.2 i hi1 hip; rw [hc_base] at h; linarith [(hbounds ⟨i, hip⟩).2]
              eq_23_ge := fun i hi1 hip ↦ by
                have h := hcard.2 i hi1 hip; rw [hc_base] at h; linarith [(hbounds ⟨i, hip⟩).1]
              eq_24_le := by have h := hcard.1; rw [hc_base] at h; linarith [(hbounds ⟨0, hp⟩).2]
              eq_24_ge := by have h := hcard.1; rw [hc_base] at h; linarith [(hbounds ⟨0, hp⟩).1] }⟩

/-- Feasibility of `(M1P)` is equivalent to `G.EquitablyColorable p` (`1 ≤ p`). -/
theorem nonempty_m1pSol_iff_equitablyColorable (G : SimpleGraph V) (p : ℕ) (hp : 1 ≤ p) :
    Nonempty (M1PSol G p hp) ↔ G.EquitablyColorable p :=
  (nonempty_m1pSol_iff_nonempty_m1pReducedSol G p hp).trans
    (nonempty_m1pReducedSol_iff_equitablyColorable G p hp)
end EquitablePartialOrdering

/-! ### Section 3.3: Model `(M1)` for Maximum Equitable Color Class Cardinality -/
section ModelM1
variable {V : Type*} [Fintype V]
namespace M1Sol
variable {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k}
theorem obj_eq_card_fiber_zero {M : ℤ} (sol : M1Sol G k hk M) :
    sol.obj = ((sol.toPartialOrderBaseSol.toColoring.fiber ⟨0, hk⟩).card : ℤ) :=
  (lemma1_colorClass_card sol.toPartialOrderBaseSol).1.symm
private lemma card_fiber_le_zero {M : ℤ} (sol : M1Sol G k hk M) : ∀ i : Fin k,
    #(sol.toPartialOrderBaseSol.toColoring.fiber i) ≤
      #(sol.toPartialOrderBaseSol.toColoring.fiber ⟨0, hk⟩)
  | ⟨0, _⟩ => le_rfl
  | ⟨m + 1, hm⟩ => by
    classical
    have h6 := sol.eqN_order6 (m + 1) (Nat.succ_pos m) hm
    have hcard := lemma1_colorClass_card sol.toPartialOrderBaseSol
    have h0 := hcard.1; have hc1 := hcard.2 (m + 1) (Nat.succ_pos m) hm
    exact Int.ofNat_le.mp (by linarith)

/-- Soundness of `(M1)`: the induced coloring of any feasible solution is nonempty-equitable. -/
theorem toColoring_isNonemptyEquitable {M : ℤ} (sol : M1Sol G k hk M) :
    sol.toPartialOrderBaseSol.toColoring.IsNonemptyEquitable := by
  classical
  rw [Coloring.isNonemptyEquitable_iff_fiber]; intro i j _ hj
  have h1 := sol.card_fiber_le_zero i
  have h2 : #(sol.toPartialOrderBaseSol.toColoring.fiber ⟨0, hk⟩) ≤
      #(sol.toPartialOrderBaseSol.toColoring.fiber j) + 1 := by
    rcases j with ⟨_ | m, hm⟩
    · omega
    · have hcard := lemma1_colorClass_card sol.toPartialOrderBaseSol
      have h0 := hcard.1; have hc1 := hcard.2 (m + 1) (Nat.succ_pos m) hm
      have h7 := sol.eqN_order7 (m + 1) (Nat.succ_pos m) hm
      have h8 := sol.eqN_order8 (m + 1) (Nat.succ_pos m) hm
      rcases sol.v_bin ⟨m + 1, hm⟩ with hv | hv
      · simp only [hv, mul_zero, add_zero] at h7; exact Int.ofNat_le.mp (by push_cast; linarith)
      · simp only [hv, mul_one] at h8; have := Finset.card_pos.mpr hj; omega
  omega

/-- Soundness of `(M1)` objective: for `Nonempty V`, `sol.obj` never exceeds
`G.maxEquitableClassCard`. -/
theorem obj_le_maxEquitableClassCard [Nonempty V] {M : ℤ} (sol : M1Sol G k hk M) :
    sol.obj ≤ (G.maxEquitableClassCard : ℤ) := by
  classical
  let c := sol.toPartialOrderBaseSol.toColoring
  obtain ⟨_, _, c', e, hc', hfib, _, _⟩ :=
    c.exists_equitable_of_isNonemptyEquitable sol.toColoring_isNonemptyEquitable
  have h0_ne : (c.fiber ⟨0, hk⟩).Nonempty := by
    rw [← Finset.card_pos]; by_contra! h0_empty
    have hsum_le : Fintype.card V ≤ 0 := (c.sum_card_fiber.symm.trans_le (Finset.sum_le_sum
      fun i _ ↦ (sol.card_fiber_le_zero i).trans (by omega))).trans_eq (by simp)
    exact absurd (Nat.eq_zero_of_le_zero hsum_le) (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
  have h0_mem : ⟨0, hk⟩ ∈ Finset.univ.filter (fun i : Fin k ↦ (c.fiber i).Nonempty) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne⟩
  have hfib0 : c.fiber ⟨0, hk⟩ = c'.fiber (e.symm ⟨⟨0, hk⟩, h0_mem⟩) := by
    rw [hfib, e.apply_symm_apply]
  rw [sol.obj_eq_card_fiber_zero]; change ((c.fiber ⟨0, hk⟩).card : ℤ) ≤ _
  rw [hfib0]
  exact Int.ofNat_le.mpr (card_fiber_le_maxEquitableClassCard hc' _)
end M1Sol

/-- **Lemma 2** (`\ref{lemma2}`): for any lower bound `k₀ ≥ 1` with `(k₀ : ℕ∞) ≤
G.equitableChromaticNumber` and `⌈|V| / k₀⌉ ≤ M`, every equitable `p`-coloring (`1 ≤ p ≤ k`)
lifts to a feasible solution of `(M1)` with objective `⌈|V| / p⌉`. -/
theorem lemma2_m1_bigM_valid {G : SimpleGraph V} {k k₀ p : ℕ} {M : ℤ}
    (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (hp : 1 ≤ p) (hpk : p ≤ k)
    {c : G.Coloring (Fin p)} (hc : c.IsEquitable) :
    ∃ sol : M1Sol G k hk M, sol.obj = ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ := by
  classical
  obtain ⟨i₀, hi₀⟩ := c.exists_card_fiber_eq_ceil_div hp hc
  let σ : Equiv.Perm (Fin p) := Equiv.swap ⟨0, hp⟩ i₀
  let c' : G.Coloring (Fin k) := Coloring.mk (fun x ↦ Fin.castLE hpk (σ (c x))) fun {x₁ x₂} h e ↦
    c.valid h (σ.injective (Fin.castLE_injective hpk e))
  let base : PartialOrderBaseSol G k hk := PartialOrderBaseSol.ofColoring hk c'
  have hc'_base : base.toColoring = c' := PartialOrderBaseSol.toColoring_ofColoring hk c'
  have hcard := lemma1_colorClass_card base
  have hfib_lt : ∀ (m : ℕ) (hmp : m < p),
      c'.fiber ⟨m, lt_of_lt_of_le hmp hpk⟩ = c.fiber (σ.symm ⟨m, hmp⟩) := fun m hmp ↦ by
    ext x; rw [c'.mem_fiber, c.mem_fiber, Fin.ext_iff, Equiv.eq_symm_apply, Fin.ext_iff]; rfl
  have hfib_ge : ∀ (m : ℕ) (hpm : p ≤ m) (hmk : m < k), c'.fiber ⟨m, hmk⟩ = ∅ := fun m hpm hmk ↦ by
    ext x; rw [c'.mem_fiber]; simp only [Finset.notMem_empty, iff_false]
    intro heq; have hv := congrArg Fin.val heq; change (σ (c x)).val = m at hv
    have := (σ (c x)).isLt; omega
  have hfib0 : #(c'.fiber ⟨0, hk⟩) = (Fintype.card V + p - 1) / p := by
    have h0_eq : (⟨0, hk⟩ : Fin k) = ⟨0, lt_of_lt_of_le hp hpk⟩ := rfl
    rw [h0_eq, hfib_lt 0 hp]; simp [σ, hi₀]
  have hc0 : (((Fintype.card V + p - 1) / p : ℕ) : ℤ) =
      (Fintype.card V : ℤ) - ∑ x : V, base.y ⟨0, hk⟩ x := by
    have h := hcard.1; rwa [hc'_base, hfib0] at h
  have hzero : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hpi : p ≤ i) (hik : i < k),
      (∑ x : V, base.y ⟨i - 1, by omega⟩ x) - ∑ x : V, base.y ⟨i, hik⟩ x = 0 :=
        fun i hi1 hpi hik ↦ by
    have h := hcard.2 i hi1 hik; rw [hc'_base, hfib_ge i hpi hik, Finset.card_empty,
      Nat.cast_zero] at h
    exact h.symm
  have hceil_p : (((Fintype.card V + p - 1) / p : ℕ) : ℤ) = ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ :=
    (nat_ceil_div_eq_int_ceil_rat hp).symm
  have hceil_le_M : ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ ≤ M :=
    (Int.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (Nat.cast_le.mpr (Nat.cast_le.mp (hk₀_le.trans
        (EquitablyColorable.equitableChromaticNumber_le ⟨c, hc⟩)))))).trans hM
  have hfib_le_ceil : ∀ (m : ℕ) (hmp : m < p),
      (#(c.fiber (σ.symm ⟨m, hmp⟩)) : ℤ) ≤ (((Fintype.card V + p - 1) / p : ℕ) : ℤ) := fun m hmp ↦
    Int.ofNat_le.mpr ((Coloring.isEquitableColoring_iff_isEquitable.mpr hc).card_fiber_le_ceil_div
      hp (σ.symm ⟨m, hmp⟩))
  let vVar : Fin k → ℤ := fun j ↦ if j.val < p then 0 else 1
  refine ⟨{ toPartialOrderBaseSol := base, v := vVar
            v_bin := fun j ↦ by dsimp only [vVar]; split_ifs <;> simp
            eqN_order6 := fun i hi1 hik ↦ by
              by_cases hip : i < p
              · have hci := hcard.2 i hi1 hik; rw [hc'_base, hfib_lt i hip] at hci
                have := hfib_le_ceil i hip; linarith
              · have hz := hzero i hi1 (not_lt.mp hip) hik
                have : (0 : ℤ) ≤ M :=
                  (Nat.cast_nonneg _).trans (hceil_p.trans_le hceil_le_M); linarith
            eqN_order7 := fun i hi1 hik ↦ by
              dsimp only [vVar]
              by_cases hip : i < p
              · have hci := hcard.2 i hi1 hik; simp only [hip, ↓reduceIte, mul_zero, add_zero]
                rw [hc'_base, hfib_lt i hip] at hci
                have heq_f := (Coloring.isEquitable_iff_card_filter.mp hc) i₀ (σ.symm ⟨i, hip⟩)
                change #(c.fiber i₀) ≤ #(c.fiber (σ.symm ⟨i, hip⟩)) + 1 at heq_f; rw [hi₀] at heq_f
                have : (((Fintype.card V + p - 1) / p : ℕ) : ℤ) ≤
                    (#(c.fiber (σ.symm ⟨i, hip⟩)) : ℤ) + 1 := by exact_mod_cast heq_f
                linarith
              · have hz := hzero i hi1 (not_lt.mp hip) hik; simp only [hip, ↓reduceIte,
                mul_one]; linarith
            eqN_order8 := fun i hi1 hik ↦ by
              dsimp only [vVar]
              by_cases hip : i < p
              · have hci := hcard.2 i hi1 hik; simp only [hip, ↓reduceIte, mul_zero, add_zero]
                rw [hc'_base, hfib_lt i hip] at hci; have := hfib_le_ceil i hip; linarith
              · have hz := hzero i hi1 (not_lt.mp hip) hik; simp only [hip, ↓reduceIte,
                mul_one]; linarith },
    hc0.symm.trans hceil_p⟩

/-- Attainment of `G.maxEquitableClassCard` in `(M1)` whenever `1 ≤ k₀`,
`(k₀ : ℕ∞) ≤ G.equitableChromaticNumber`, `⌈|V| / k₀⌉ ≤ M`, `Nonempty V`, and
`G.equitableChromaticNumber.toNat ≤ k`. -/
theorem exists_m1Sol_obj_eq_maxEquitableClassCard [Nonempty V] {G : SimpleGraph V} {k k₀ : ℕ}
    {M : ℤ} (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (hχk : G.equitableChromaticNumber.toNat ≤ k) :
    ∃ sol : M1Sol G k hk M, sol.obj = (G.maxEquitableClassCard : ℤ) := by
  obtain ⟨c, hc⟩ := G.equitablyColorable_toNat_equitableChromaticNumber
  obtain ⟨sol, hobj⟩ := lemma2_m1_bigM_valid hk hk₀ hk₀_le hM
    G.toNat_equitableChromaticNumber_pos hχk hc
  exact ⟨sol, hobj.trans G.cast_maxEquitableClassCard_eq_ceil_rat.symm⟩

/-- Embed any integer solution `M1Sol` into the continuous LP relaxation `M1RelaxedSol`. -/
@[expose] def M1Sol.toRelaxed {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k} {M : ℤ}
    (sol : M1Sol G k hk M) : M1RelaxedSol G k hk (M : ℚ) :=
  { y := fun i x ↦ (sol.y i x : ℚ), z := fun x i ↦ (sol.z x i : ℚ), v := fun i ↦ (sol.v i : ℚ)
    y_nonneg := fun i x ↦ by exact_mod_cast sol.toPartialOrderBaseSol.y_nonneg i x
    y_le_one := fun i x ↦ by exact_mod_cast sol.toPartialOrderBaseSol.y_le_one i x
    z_nonneg := fun x i ↦ by exact_mod_cast sol.toPartialOrderBaseSol.z_nonneg x i
    z_le_one := fun x i ↦ by exact_mod_cast sol.toPartialOrderBaseSol.z_le_one x i
    v_nonneg := fun i ↦ by rcases sol.v_bin i with h | h <;> simp [h]
    v_le_one := fun i ↦ by rcases sol.v_bin i with h | h <;> simp [h]
    eqN_order1 := fun x ↦ by exact_mod_cast sol.order1 x
    eqN_order2 := fun x ↦ by exact_mod_cast sol.order2 x
    eqN_order3 := fun x i hi ↦ by exact_mod_cast sol.order3 x i hi
    eqN_order4 := fun x i hi ↦ by exact_mod_cast sol.order4 x i hi
    eqN_order5 := fun hadj i ↦ by exact_mod_cast sol.order5 hadj i
    eqN_order6 := fun i hi1 hik ↦ by exact_mod_cast sol.eqN_order6 i hi1 hik
    eqN_order7 := fun i hi1 hik ↦ by exact_mod_cast sol.eqN_order7 i hi1 hik
    eqN_order8 := fun i hi1 hik ↦ by exact_mod_cast sol.eqN_order8 i hi1 hik }
@[simp] theorem M1Sol.toRelaxed_obj {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k} {M : ℤ}
    (sol : M1Sol G k hk M) : sol.toRelaxed.obj = (sol.obj : ℚ) := by
  simp [M1RelaxedSol.obj_def, M1Sol.obj_def, M1Sol.toRelaxed]

/-- Any upper bound `UB : ℚ` on the continuous LP relaxation `(M1)` bounds every integer
solution objective by `⌊UB⌋`. -/
theorem M1Sol.obj_le_floor_of_relaxed_ub {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k} {M : ℤ} {UB : ℚ}
    (hub : ∀ r : M1RelaxedSol G k hk (M : ℚ), r.obj ≤ UB) (sol : M1Sol G k hk M) :
    sol.obj ≤ ⌊UB⌋ :=
  Int.le_floor.mpr (sol.toRelaxed_obj ▸ hub sol.toRelaxed)

/-- Any upper bound `UB : ℚ` on the continuous LP relaxation `(M1)` (with valid `k`, `k₀`, `M`)
bounds `G.maxEquitableClassCard` by `⌊UB⌋` (`Section 4.1`, step 1). -/
theorem maxEquitableClassCard_le_floor_of_m1_relaxed_ub [Nonempty V] {G : SimpleGraph V} {k k₀ : ℕ}
    {M : ℤ} {UB : ℚ} (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (hχk : G.equitableChromaticNumber.toNat ≤ k)
    (hub : ∀ r : M1RelaxedSol G k hk (M : ℚ), r.obj ≤ UB) :
    (G.maxEquitableClassCard : ℤ) ≤ ⌊UB⌋ := by
  obtain ⟨sol, hobj⟩ := exists_m1Sol_obj_eq_maxEquitableClassCard hk hk₀ hk₀_le hM hχk
  exact hobj ▸ sol.obj_le_floor_of_relaxed_ub hub
end ModelM1
end Papers.arxiv_2106_03409
