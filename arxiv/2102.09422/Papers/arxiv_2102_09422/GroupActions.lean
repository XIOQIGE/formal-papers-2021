module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422v1, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09422.IdealRelations
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Abel

/-!
# Linear and Vertex-Permutation Group Actions on Distinguished Elements in $\Lambda^{S^2}_V$

Action of $\mathrm{End}_k(V_d)$ and $S_d$ on $E_d \in \Lambda^{S^2}_{V_d}(2d + 1)$, four-vertex
cross-edge block negation, action of $S_{2d}$ on $E_d$, and existence of homogeneous cycle-free
representatives of $E_d$ with any prescribed basis entry at a chosen position, proved under
standard Lean axioms.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.09422v1`): Section 2, Lemma 2.1 (`GLLem`,
`main.tex:705-755`), Lemma 2.2 (`actions2n`, `main.tex:759-977`), Remark 2.3 (`main.tex:979-980`),
and Section 4, Lemma 4.2 (`lemma3x`, `main.tex:1519-1539`).
-/

public section

namespace Papers.arxiv_2102_09422

open SimpleGraph Finset
open scoped TensorProduct

section GeneralLinearAction

/-- Determinant of the basis-permutation endomorphism `permBasis b τ`. -/
@[simp] theorem det_permBasis {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {d : ℕ}
    (b : Module.Basis (Fin d) k V) (τ : Equiv.Perm (Fin d)) :
    LinearMap.det (permBasis b τ) = Equiv.Perm.sign τ := by
  rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b (permBasis b τ) =
      (1 : Matrix (Fin d) (Fin d) k).submatrix id τ from by
    ext i j
    simp [LinearMap.toMatrix_apply, permBasis_apply, Matrix.one_apply, Finsupp.single_apply,
      eq_comm],
    Matrix.det_permute', Matrix.det_one, mul_one]

private lemma ncard_distinguishedLabel_eq {d : ℕ} (i : Fin d) :
    {p : sym2LT (2 * d) |
      edgePartitionEquivSym2LTFun d (2 * d) (distinguishedPartition d).1 p = i}.ncard =
      2 * d - 1 := by
  let S : Set (sym2LT (2 * d)) :=
    {p | edgePartitionEquivSym2LTFun d (2 * d) (distinguishedPartition d).1 p = i}
  have himg : (fun p : sym2LT (2 * d) ↦ ((edgeEquivSym2LT (2 * d)).symm p).1) '' S =
      ((distinguishedPartition d).1.comp i).edgeSet := by
    ext e
    refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ ((distinguishedPartition d).1.toEdgeLabeling_eq_iff _ i).mp
      (by simpa [S, edgePartitionEquivSym2LTFun_apply] using hp), fun he ↦ ?_⟩
    have heT := edgeSet_mono ((distinguishedPartition d).1.comp_le i) he
    refine ⟨edgeEquivSym2LT (2 * d) ⟨e, heT⟩, ?_, by simp⟩
    rw [Set.mem_ofPred_eq, edgePartitionEquivSym2LTFun_apply, Equiv.symm_apply_apply]
    exact ((distinguishedPartition d).1.toEdgeLabeling_eq_iff ⟨e, heT⟩ i).mpr he
  rw [← (distinguishedPartition d).comp_ncard_edgeSet i, ← himg]
  exact (Set.ncard_image_of_injective S
    (Subtype.val_injective.comp (edgeEquivSym2LT (2 * d)).symm.injective)).symm

private lemma toLin_diagonal_basis {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {d : ℕ} (b : Module.Basis (Fin d) k V) (D : Fin d → k) (s : Fin d) :
    Matrix.toLin b b (Matrix.diagonal D) (b s) = D s • b s := by
  rw [Matrix.toLin_self]
  exact (Finset.sum_eq_single s (fun _ _ h ↦ by simp [Matrix.diagonal_apply_ne _ h])
    (fun h ↦ (h (mem_univ s)).elim)).trans (by simp)

private lemma toLin_transvection_basis {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {d : ℕ} (b : Module.Basis (Fin d) k V) (t : Matrix.TransvectionStruct (Fin d) k)
    (s : Fin d) :
    Matrix.toLin b b t.toMatrix (b s) = b s + if s = t.j then t.c • b t.i else 0 := by
  rw [Matrix.toLin_self, Matrix.TransvectionStruct.toMatrix, Matrix.transvection]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.one_apply, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_smul]
  congr 1; by_cases hs : s = t.j
  · subst hs; exact (Finset.sum_eq_single t.i (fun _ _ h ↦ by simp [Ne.symm h])
      (fun h ↦ (h (mem_univ t.i)).elim)).trans (by simp)
  · simp [hs, Ne.symm hs]

namespace LambdaS2

/-- Diagonal action of any linear endomorphism on the distinguished element $E_d$. -/
theorem actGL_distinguished {k V : Type*} [Field k] (hchar2 : ringChar k ≠ 2)
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V) (T : V →ₗ[k] V) :
    actGL T (distinguished b) = (LinearMap.det T) ^ (2 * d - 1) • distinguished b := by
  conv_lhs => rw [← Matrix.toLin_toMatrix b b T]
  rw [← LinearMap.det_toMatrix b T]
  let c := edgePartitionEquivSym2LTFun d (2 * d) (distinguishedPartition d).1
  have hdt : distinguishedTensor b = ⨂ₜ[k] p : sym2LT (2 * d), b (c p) := by
    rw [distinguishedTensor_eq_partitionTensor, partitionTensor_def]
    simp_rw [← edgePartitionEquivSym2LTFun_apply]; rfl
  let P (A : Matrix (Fin d) (Fin d) k) : Prop :=
    actGL (Matrix.toLin b b A) (distinguished b) = (Matrix.det A) ^ (2 * d - 1) • distinguished b
  change P (LinearMap.toMatrix b b T)
  refine Matrix.diagonal_transvection_induction P (LinearMap.toMatrix b b T) ?_ ?_ ?_
  · intro D _; dsimp only [P]
    rw [distinguished_def, actGL_mkQ, hdt, Papers.arxiv_2102_09422.actGL_tprod]
    simp_rw [toLin_diagonal_basis b D]
    rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod k), map_smul, ← hdt,
      ← distinguished_def]
    congr 1; rcases Nat.eq_zero_or_pos d with rfl | _
    · simp [Matrix.det_diagonal]
    · classical
      have hfib (i : Fin d) : #{p : sym2LT (2 * d) | c p = i} = 2 * d - 1 := by
        rw [← Set.ncard_coe_finset, show (({p : sym2LT (2 * d) | c p = i} : Finset _) : Set _) =
          {p | c p = i} from by ext; simp]
        exact ncard_distinguishedLabel_eq i
      simp only [RingHom.id_apply]
      rw [← Finset.prod_fiberwise_of_maps_to' (t := Finset.univ) (g := c)
        (fun _ _ ↦ mem_univ _) D]
      simp_rw [Finset.prod_const, hfib]; rw [Finset.prod_pow, Matrix.det_diagonal]
  · intro t; dsimp only [P]
    have hd2 : 2 ≤ d := by
      have := t.i.isLt; have := t.j.isLt; have := Fin.val_ne_of_ne t.hij; omega
    rw [t.det, one_pow, one_smul]; classical
    let F₀ : Finset (sym2LT (2 * d)) := {p | c p = t.j}
    let g (F : Finset (sym2LT (2 * d))) (p : sym2LT (2 * d)) : V :=
      if p ∈ F then b t.j + t.c • b t.i else b (c p)
    have hL : (fun p ↦ Matrix.toLin b b t.toMatrix (b (c p))) = g F₀ := by
      ext p; rw [toLin_transvection_basis]; dsimp only [g, F₀]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hp <;> simp [hp]
    rw [distinguished_def, actGL_mkQ, hdt, Papers.arxiv_2102_09422.actGL_tprod, hL]
    suffices ∀ F : Finset (sym2LT (2 * d)), F ⊆ F₀ →
        mkQ k V (2 * d) (⨂ₜ[k] p, g F p) = mkQ k V (2 * d) (⨂ₜ[k] p, b (c p)) from
      this F₀ Subset.rfl
    intro F; induction F using Finset.induction_on with
    | empty => intro _; simp [g]
    | insert q F hqF ih =>
      intro hsub
      have hcq : c q = t.j := by simpa [F₀] using hsub (mem_insert_self q F)
      have hFsub := Subset.trans (subset_insert q F) hsub
      have hupd_add : g (insert q F) = Function.update (g F) q (b t.j + t.c • b t.i) := by
        ext p; by_cases hpq : p = q <;> simp [g, hpq]
      have hupd_j : Function.update (g F) q (b t.j) = g F := by
        ext p; by_cases hpq : p = q <;> simp [hpq, g, hqF, hcq]
      rw [hupd_add, MultilinearMap.map_update_add, MultilinearMap.map_update_smul, hupd_j,
        map_add, map_smul]
      have hzero : mkQ k V (2 * d) (⨂ₜ[k] p, Function.update (g F) q (b t.i) p) = 0 := by
        refine mkQ_tprod_eq_zero_of_ncard_eq_ge hchar2 (by omega) (b t.i) _ ?_
        let Si : Set (sym2LT (2 * d)) := {p | c p = t.i}
        have hqSi : q ∉ Si := fun h ↦ t.hij (h.symm.trans hcq)
        have hsub_i : insert q Si ⊆ {p | Function.update (g F) q (b t.i) p = b t.i} := by
          rintro p (rfl | hpSi); · simp
          have hpF : p ∉ F := fun hp ↦ t.hij (hpSi.symm.trans (by simpa [F₀] using hFsub hp))
          simp [show p ≠ q from fun h ↦ hqSi (h ▸ hpSi), g, hpF, show c p = t.i from hpSi]
        have hnc : (insert q Si).ncard = 2 * d := by
          rw [Set.ncard_insert_of_notMem hqSi, ncard_distinguishedLabel_eq t.i]; omega
        exact hnc.symm.le.trans (Set.ncard_le_ncard hsub_i)
      rw [hzero, smul_zero, add_zero, ih hFsub]
  · intro A B hA hB; dsimp only [P] at hA hB ⊢
    rw [Matrix.toLin_mul b b b A B, ← Module.End.mul_eq_comp,
      LinearMap.congr_fun (actGL_mul _ _) _, mul_apply_eq_comp, hB, map_smul, hA, smul_smul,
      Matrix.det_mul, mul_pow, mul_comm (B.det ^ (2 * d - 1))]

/-- Action of a basis-permutation endomorphism on the distinguished element $E_d$. -/
theorem permBasis_distinguished {k V : Type*} [Field k] (hchar2 : ringChar k ≠ 2)
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    (τ : Equiv.Perm (Fin d)) :
    actGL (permBasis b τ) (distinguished b) =
      (Equiv.Perm.sign τ : k) ^ (2 * d - 1) • distinguished b := by
  rw [actGL_distinguished hchar2 b (permBasis b τ), det_permBasis]

end LambdaS2

end GeneralLinearAction

section FourVertexAndPermVertex

private def uEdge {n : ℕ} (a b : Fin n) (h : a ≠ b) : sym2LT n := edgeEquivSym2LT n ⟨s(a, b), h⟩
private lemma uEdge_symm {n : ℕ} {a b : Fin n} (h : a ≠ b) : uEdge a b h = uEdge b a h.symm := by
  simp only [uEdge, Sym2.eq_swap]
private lemma uEdge_of_lt {n : ℕ} {a b : Fin n} (h : a < b) :
    uEdge a b h.ne = ⟨(a, b), h⟩ := edgeEquivSym2LT_apply_mk_of_lt h
private lemma uEdge_ne {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (h1 : ¬(a = c ∧ b = d)) (h2 : ¬(a = d ∧ b = c)) : uEdge a b hab ≠ uEdge c d hcd := by
  intro heq; have hs := congrArg (fun p ↦ ((edgeEquivSym2LT n).symm p).1) heq
  simp only [uEdge, Equiv.symm_apply_apply, Sym2.eq_iff] at hs; exact hs.elim h1 h2

private def uTriUpdate {V : Type*} {n : ℕ} (f : sym2LT n → V) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (u v w : V) : sym2LT n → V :=
  Function.update (Function.update (Function.update f (uEdge x y hxy) u) (uEdge x z hxz) v)
    (uEdge y z hyz) w

private lemma uTriUpdate_xy {V : Type*} {n : ℕ} {f : sym2LT n → V} {x y z : Fin n}
    {hxy : x ≠ y} {hxz : x ≠ z} {hyz : y ≠ z} {u v w : V} :
    uTriUpdate f hxy hxz hyz u v w (uEdge x y hxy) = u := by
  simp [uTriUpdate, uEdge_ne hxy hyz (by tauto) (by tauto),
    uEdge_ne hxy hxz (by tauto) (by tauto)]
private lemma uTriUpdate_xz {V : Type*} {n : ℕ} {f : sym2LT n → V} {x y z : Fin n}
    {hxy : x ≠ y} {hxz : x ≠ z} {hyz : y ≠ z} {u v w : V} :
    uTriUpdate f hxy hxz hyz u v w (uEdge x z hxz) = v := by
  simp [uTriUpdate, uEdge_ne hxz hyz (by tauto) (by tauto)]
private lemma uTriUpdate_yz {V : Type*} {n : ℕ} {f : sym2LT n → V} {x y z : Fin n}
    {hxy : x ≠ y} {hxz : x ≠ z} {hyz : y ≠ z} {u v w : V} :
    uTriUpdate f hxy hxz hyz u v w (uEdge y z hyz) = w := by simp [uTriUpdate]
private lemma uTriUpdate_of_ne {V : Type*} {n : ℕ} (f : sym2LT n → V) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (u v w : V) {p : sym2LT n}
    (h₁ : p ≠ uEdge x y hxy) (h₂ : p ≠ uEdge x z hxz) (h₃ : p ≠ uEdge y z hyz) :
    uTriUpdate f hxy hxz hyz u v w p = f p := by simp [uTriUpdate, h₁, h₂, h₃]
private lemma uTriUpdate_swap_yz {V : Type*} {n : ℕ} (f : sym2LT n → V) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (u v w : V) :
    uTriUpdate f hxy hxz hyz u v w = uTriUpdate f hxz hxy hyz.symm v u w := by
  simp only [uTriUpdate, uEdge_symm hyz]
  rw [Function.update_comm (uEdge_ne hxy hxz (by tauto) (by tauto))]
private lemma uTriUpdate_swap_xy {V : Type*} {n : ℕ} (f : sym2LT n → V) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (u v w : V) :
    uTriUpdate f hxy hxz hyz u v w = uTriUpdate f hxy.symm hyz hxz u w v := by
  simp only [uTriUpdate, uEdge_symm hxy]
  rw [Function.update_comm (uEdge_ne hxz hyz (by tauto) (by tauto))]

private lemma mkQ_uTri_three_sum {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] {n : ℕ} (f : sym2LT n → V) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (r c : V) :
    LambdaS2.mkQ k V n (⨂ₜ[k] p, uTriUpdate f hxy hxz hyz r r c p) +
      LambdaS2.mkQ k V n (⨂ₜ[k] p, uTriUpdate f hxy hxz hyz r c r p) +
      LambdaS2.mkQ k V n (⨂ₜ[k] p, uTriUpdate f hxy hxz hyz c r r p) = 0 := by
  let S {a b m : Fin n} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) : LambdaS2 k V n :=
    LambdaS2.mkQ k V n (⨂ₜ[k] p, uTriUpdate f hab ham hbm r r c p) +
      LambdaS2.mkQ k V n (⨂ₜ[k] p, uTriUpdate f hab ham hbm r c r p) +
      LambdaS2.mkQ k V n (⨂ₜ[k] p, uTriUpdate f hab ham hbm c r r p)
  have hlt {a b m : Fin n} (h1 : a < b) (hbm : b < m) : S h1.ne (h1.trans hbm).ne hbm.ne = 0 := by
    have heq (u v w : V) : uTriUpdate f h1.ne (h1.trans hbm).ne hbm.ne u v w =
        triangleUpdate f h1 hbm u v w := by
      rw [uTriUpdate, triangleUpdate_def, uEdge_of_lt h1, uEdge_of_lt (h1.trans hbm),
        uEdge_of_lt hbm]
    dsimp only [S]; simp only [heq, ← triangleTprod_def]
    exact LambdaS2.mkQ_triangle_three_sum_eq_zero h2 f h1 hbm r c
  have hsyz {a b m : Fin n} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) :
      S hab ham hbm = S ham hab hbm.symm := by
    dsimp only [S]; simp only [uTriUpdate_swap_yz f hab ham hbm]; abel
  have hsxy {a b m : Fin n} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) :
      S hab ham hbm = S hab.symm hbm ham := by
    dsimp only [S]; simp only [uTriUpdate_swap_xy f hab ham hbm]; abel
  change S hxy hxz hyz = 0
  rcases hxy.lt_or_gt with c1 | c1 <;> rcases hyz.lt_or_gt with c2 | c2 <;>
    rcases hxz.lt_or_gt with c3 | c3
  exacts [hlt c1 c2, (lt_asymm (c1.trans c2) c3).elim, (hsyz _ _ _).trans (hlt c3 c2),
    (hsyz _ _ _).trans ((hsxy _ _ _).trans (hlt c3 c1)), (hsxy _ _ _).trans (hlt c1 c3),
    (hsxy _ _ _).trans ((hsyz _ _ _).trans (hlt c2 c3)), (lt_asymm (c2.trans c1) c3).elim,
    (hsxy _ _ _).trans ((hsyz _ _ _).trans ((hsxy _ _ _).trans (hlt c2 c1)))]

attribute [irreducible] uTriUpdate

private lemma uTriSelf_of_eq {V : Type*} {n : ℕ} {f : sym2LT n → V} {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {u v w : V}
    (h1 : f (uEdge x y hxy) = u) (h2 : f (uEdge x z hxz) = v) (h3 : f (uEdge y z hyz) = w) :
    uTriUpdate f hxy hxz hyz u v w = f := by
  ext p; rw [← h1, ← h2, ← h3]
  by_cases h₁ : p = uEdge x y hxy; · subst h₁; exact uTriUpdate_xy
  by_cases h₂ : p = uEdge x z hxz; · subst h₂; exact uTriUpdate_xz
  by_cases h₃ : p = uEdge y z hyz; · subst h₃; exact uTriUpdate_yz
  exact uTriUpdate_of_ne f hxy hxz hyz _ _ _ h₁ h₂ h₃

private lemma mkQ_tprod_zero_of_uEdge {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} {g : sym2LT n → V} {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (m : V)
    (h₁ : g (uEdge x y hxy) = m) (h₂ : g (uEdge x z hxz) = m) (h₃ : g (uEdge y z hyz) = m) :
    LambdaS2.mkQ k V n (⨂ₜ[k] p, g p) = 0 := by
  have hord {a b c : Fin n} (hab : a < b) (hbc : b < c)
      (e₁ : g (uEdge a b hab.ne) = m) (e₂ : g (uEdge a c (hab.trans hbc).ne) = m)
      (e₃ : g (uEdge b c hbc.ne) = m) : LambdaS2.mkQ k V n (⨂ₜ[k] p, g p) = 0 := by
    rw [uEdge_of_lt hab] at e₁; rw [uEdge_of_lt (hab.trans hbc)] at e₂; rw [uEdge_of_lt hbc] at e₃
    rw [LambdaS2.mkQ_eq_zero_iff]
    exact tprod_mem_idealS2 hab hbc (e₁.trans e₂.symm) (e₂.trans e₃.symm)
  rcases hxy.lt_or_gt with c1 | c1 <;> rcases hyz.lt_or_gt with c2 | c2 <;>
    rcases hxz.lt_or_gt with c3 | c3
  exacts [hord c1 c2 h₁ h₂ h₃, (lt_asymm (c1.trans c2) c3).elim,
    hord c3 c2 h₂ h₁ (uEdge_symm hyz ▸ h₃),
    hord c3 c1 (uEdge_symm hxz ▸ h₂) (uEdge_symm hyz ▸ h₃) h₁,
    hord c1 c3 (uEdge_symm hxy ▸ h₁) h₃ h₂,
    hord c2 c3 h₃ (uEdge_symm hxy ▸ h₁) (uEdge_symm hxz ▸ h₂),
    (lt_asymm (c2.trans c1) c3).elim,
    hord c2 c1 (uEdge_symm hyz ▸ h₃) (uEdge_symm hxz ▸ h₂) (uEdge_symm hxy ▸ h₁)]

private lemma uTri_ne_right {V : Type*} {n : ℕ} {f : sym2LT n → V} {x y z : Fin n}
    {hxy : x ≠ y} {hxz : x ≠ z} {hyz : y ≠ z} {u v w : V} {a b : Fin n} {hab : a ≠ b}
    (hb1 : b ≠ x) (hb2 : b ≠ y) (hb3 : b ≠ z) :
    uTriUpdate f hxy hxz hyz u v w (uEdge a b hab) = f (uEdge a b hab) :=
  uTriUpdate_of_ne f hxy hxz hyz u v w (uEdge_ne hab hxy (·.2 |> hb2) (·.2 |> hb1))
    (uEdge_ne hab hxz (·.2 |> hb3) (·.2 |> hb1)) (uEdge_ne hab hyz (·.2 |> hb3) (·.2 |> hb2))

private lemma uTri_ne_left {V : Type*} {n : ℕ} {f : sym2LT n → V} {x y z : Fin n}
    {hxy : x ≠ y} {hxz : x ≠ z} {hyz : y ≠ z} {u v w : V} {a b : Fin n} {hab : a ≠ b}
    (ha1 : a ≠ x) (ha2 : a ≠ y) (ha3 : a ≠ z) :
    uTriUpdate f hxy hxz hyz u v w (uEdge a b hab) = f (uEdge a b hab) :=
  uTriUpdate_of_ne f hxy hxz hyz u v w (uEdge_ne hab hxy (·.1 |> ha1) (·.1 |> ha2))
    (uEdge_ne hab hxz (·.1 |> ha1) (·.1 |> ha3)) (uEdge_ne hab hyz (·.1 |> ha2) (·.1 |> ha3))

namespace LambdaS2

/-- Negation identity in `LambdaS2` under swapping the four cross-edge entries `(b, a, a, b)` and
`(a, b, b, a)` between two ordered vertex pairs `(u₁, u₂)` and `(v₁, v₂)`. -/
theorem fourVertexBlockSwap {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] {n : ℕ} {f g : sym2LT n → V}
    {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ < u₂) (huv : u₂ < v₁) (hv : v₁ < v₂) (a b : V)
    (hfg : ∀ p : sym2LT n, p ≠ ⟨(u₁, v₁), hu.trans huv⟩ →
      p ≠ ⟨(u₁, v₂), (hu.trans huv).trans hv⟩ → p ≠ ⟨(u₂, v₁), huv⟩ →
      p ≠ ⟨(u₂, v₂), huv.trans hv⟩ → g p = f p)
    (hu₁₂ : f ⟨(u₁, u₂), hu⟩ = a) (hv₁₂ : f ⟨(v₁, v₂), hv⟩ = b)
    (hf₁₁ : f ⟨(u₁, v₁), hu.trans huv⟩ = b) (hf₁₂ : f ⟨(u₁, v₂), (hu.trans huv).trans hv⟩ = a)
    (hf₂₁ : f ⟨(u₂, v₁), huv⟩ = a) (hf₂₂ : f ⟨(u₂, v₂), huv.trans hv⟩ = b)
    (hg₁₁ : g ⟨(u₁, v₁), hu.trans huv⟩ = a) (hg₁₂ : g ⟨(u₁, v₂), (hu.trans huv).trans hv⟩ = b)
    (hg₂₁ : g ⟨(u₂, v₁), huv⟩ = b) (hg₂₂ : g ⟨(u₂, v₂), huv.trans hv⟩ = a) :
    mkQ k V n (⨂ₜ[k] p, g p) = -mkQ k V n (⨂ₜ[k] p, f p) := by
  have hu₁v₁ := hu.trans huv; have hu₂v₂ := huv.trans hv; have hu₁v₂ := hu₁v₁.trans hv
  have e₁₂ := hu.ne; have e₂₁ := huv.ne; have ev₁₂ := hv.ne
  have e₁₁ := hu₁v₁.ne; have ev₂₂ := hu₂v₂.ne; have ev₁₂' := hu₁v₂.ne
  have hgu₁₂ : g (uEdge u₁ u₂ e₁₂) = a := by
    rw [uEdge_of_lt hu]
    exact (hfg _ (fun e ↦ e₂₁ (congrArg (·.1.2) e)) (fun e ↦ ev₂₂ (congrArg (·.1.2) e))
      (fun e ↦ e₁₂ (congrArg (·.1.1) e)) (fun e ↦ e₁₂ (congrArg (·.1.1) e))).trans hu₁₂
  have hgv₁₂ : g (uEdge v₁ v₂ ev₁₂) = b := by
    rw [uEdge_of_lt hv]
    exact (hfg _ (fun e ↦ e₁₁ (congrArg (·.1.1) e).symm) (fun e ↦ e₁₁ (congrArg (·.1.1) e).symm)
      (fun e ↦ e₂₁ (congrArg (·.1.1) e).symm) (fun e ↦ e₂₁ (congrArg (·.1.1) e).symm)).trans hv₁₂
  rw [← uEdge_of_lt hu] at hu₁₂; rw [← uEdge_of_lt hv] at hv₁₂
  rw [← uEdge_of_lt hu₁v₁] at hf₁₁ hg₁₁; rw [← uEdge_of_lt hu₁v₂] at hf₁₂ hg₁₂
  rw [← uEdge_of_lt huv] at hf₂₁ hg₂₁; rw [← uEdge_of_lt hu₂v₂] at hf₂₂ hg₂₂
  let h₁ := uTriUpdate g e₁₁ ev₁₂' ev₁₂ b b a
  let h₂ := uTriUpdate h₁ e₁₂ ev₁₂' ev₂₂ a a b
  have hh₁_u₁₂ : h₁ (uEdge u₁ u₂ e₁₂) = a := (uTri_ne_right (f := g) e₁₂.symm e₂₁ ev₂₂).trans hgu₁₂
  have hh₁_u₂v₁ : h₁ (uEdge u₂ v₁ e₂₁) = b := (uTri_ne_left (f := g) e₁₂.symm e₂₁ ev₂₂).trans hg₂₁
  have hh₁_u₂v₂ : h₁ (uEdge u₂ v₂ ev₂₂) = a := (uTri_ne_left (f := g) e₁₂.symm e₂₁ ev₂₂).trans hg₂₂
  have hs₁ : mkQ k V n (⨂ₜ[k] p, g p) = -mkQ k V n (⨂ₜ[k] p, h₁ p) := by
    have h := mkQ_uTri_three_sum h2 g e₁₁ ev₁₂' ev₁₂ b a
    rw [mkQ_tprod_zero_of_uEdge (g := uTriUpdate g e₁₁ ev₁₂' ev₁₂ b a b) e₁₂ ev₁₂' ev₂₂ a
        ((uTri_ne_right (f := g) e₁₂.symm e₂₁ ev₂₂).trans hgu₁₂) uTriUpdate_xz
        ((uTri_ne_left (f := g) e₁₂.symm e₂₁ ev₂₂).trans hg₂₂),
      uTriSelf_of_eq e₁₁ ev₁₂' ev₁₂ hg₁₁ hg₁₂ hgv₁₂, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hs₂ : mkQ k V n (⨂ₜ[k] p, h₁ p) = -mkQ k V n (⨂ₜ[k] p, h₂ p) := by
    have h := mkQ_uTri_three_sum h2 h₁ e₁₂ ev₁₂' ev₂₂ a b
    rw [mkQ_tprod_zero_of_uEdge e₁₂ e₁₁ e₂₁ b uTriUpdate_xy
        ((uTri_ne_right e₁₁.symm e₂₁.symm ev₁₂).trans uTriUpdate_xy)
        ((uTri_ne_right e₁₁.symm e₂₁.symm ev₁₂).trans hh₁_u₂v₁),
      uTriSelf_of_eq e₁₂ ev₁₂' ev₂₂ hh₁_u₁₂ uTriUpdate_xz hh₁_u₂v₂, add_zero, add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hs₃ : mkQ k V n (⨂ₜ[k] p, h₂ p) =
      -mkQ k V n (⨂ₜ[k] p, uTriUpdate h₂ e₂₁ ev₂₂ ev₁₂ a b b p) := by
    have h := mkQ_uTri_three_sum h2 h₂ e₂₁ ev₂₂ ev₁₂ b a
    rw [mkQ_tprod_zero_of_uEdge (g := uTriUpdate h₂ e₂₁ ev₂₂ ev₁₂ b a b) e₁₂ ev₁₂' ev₂₂ a
        ((uTri_ne_left e₁₂ e₁₁ ev₁₂').trans uTriUpdate_xy)
        ((uTri_ne_left e₁₂ e₁₁ ev₁₂').trans uTriUpdate_xz) uTriUpdate_xz,
      uTriSelf_of_eq e₂₁ ev₂₂ ev₁₂ ((uTri_ne_right e₁₁.symm e₂₁.symm ev₁₂).trans hh₁_u₂v₁)
        uTriUpdate_yz ((uTri_ne_left e₁₁.symm e₂₁.symm ev₁₂).trans uTriUpdate_yz), add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hfin : uTriUpdate h₂ e₂₁ ev₂₂ ev₁₂ a b b = f := by
    ext p
    by_cases hp1 : p = uEdge u₂ v₁ e₂₁; · subst hp1; exact uTriUpdate_xy.trans hf₂₁.symm
    by_cases hp2 : p = uEdge u₂ v₂ ev₂₂; · subst hp2; exact uTriUpdate_xz.trans hf₂₂.symm
    by_cases hp3 : p = uEdge v₁ v₂ ev₁₂; · subst hp3; exact uTriUpdate_yz.trans hv₁₂.symm
    rw [uTriUpdate_of_ne h₂ e₂₁ ev₂₂ ev₁₂ a b b hp1 hp2 hp3]; dsimp only [h₂]
    by_cases hp4 : p = uEdge u₁ u₂ e₁₂; · subst hp4; exact uTriUpdate_xy.trans hu₁₂.symm
    by_cases hp5 : p = uEdge u₁ v₂ ev₁₂'; · subst hp5; exact uTriUpdate_xz.trans hf₁₂.symm
    rw [uTriUpdate_of_ne h₁ e₁₂ ev₁₂' ev₂₂ a a b hp4 hp5 hp2]; dsimp only [h₁]
    by_cases hp6 : p = uEdge u₁ v₁ e₁₁; · subst hp6; exact uTriUpdate_xy.trans hf₁₁.symm
    rw [uTriUpdate_of_ne g e₁₁ ev₁₂' ev₁₂ b b a hp6 hp5 hp3]
    rw [uEdge_of_lt hu₁v₁] at hp6; rw [uEdge_of_lt hu₁v₂] at hp5
    rw [uEdge_of_lt huv] at hp1; rw [uEdge_of_lt hu₂v₂] at hp2; exact hfg p hp6 hp5 hp1 hp2
  rw [hs₁, hs₂, neg_neg, hs₃, hfin]

/-- Field specialization of `fourVertexBlockSwap` when `ringChar K ≠ 2`. -/
theorem fourVertexBlockSwap_of_ringChar_ne_two {K W : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup W] [Module K W] {n : ℕ} {f g : sym2LT n → W}
    {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ < u₂) (huv : u₂ < v₁) (hv : v₁ < v₂) (a b : W)
    (hfg : ∀ p : sym2LT n, p ≠ ⟨(u₁, v₁), hu.trans huv⟩ →
      p ≠ ⟨(u₁, v₂), (hu.trans huv).trans hv⟩ → p ≠ ⟨(u₂, v₁), huv⟩ →
      p ≠ ⟨(u₂, v₂), huv.trans hv⟩ → g p = f p)
    (hu₁₂ : f ⟨(u₁, u₂), hu⟩ = a) (hv₁₂ : f ⟨(v₁, v₂), hv⟩ = b)
    (hf₁₁ : f ⟨(u₁, v₁), hu.trans huv⟩ = b) (hf₁₂ : f ⟨(u₁, v₂), (hu.trans huv).trans hv⟩ = a)
    (hf₂₁ : f ⟨(u₂, v₁), huv⟩ = a) (hf₂₂ : f ⟨(u₂, v₂), huv.trans hv⟩ = b)
    (hg₁₁ : g ⟨(u₁, v₁), hu.trans huv⟩ = a) (hg₁₂ : g ⟨(u₁, v₂), (hu.trans huv).trans hv⟩ = b)
    (hg₂₁ : g ⟨(u₂, v₁), huv⟩ = b) (hg₂₂ : g ⟨(u₂, v₂), huv.trans hv⟩ = a) :
    mkQ K W n (⨂ₜ[K] p, g p) = -mkQ K W n (⨂ₜ[K] p, f p) :=
  fourVertexBlockSwap (isUnit_two_of_ringChar_ne hchar2) hu huv hv a b hfg hu₁₂ hv₁₂
    hf₁₁ hf₁₂ hf₂₁ hf₂₂ hg₁₁ hg₁₂ hg₂₁ hg₂₂

end LambdaS2

private lemma oddBlockRestore {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] {n : ℕ} {f g : sym2LT n → V}
    {u v w q r : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huq : u ≠ q) (hur : u ≠ r) (hvq : v ≠ q) (hvr : v ≠ r)
    (hwq : w ≠ q) (hwr : w ≠ r) (hqr : q ≠ r) (c₀ c₁ cs : V)
    (hfg : ∀ p : sym2LT n, p ≠ uEdge u q huq → p ≠ uEdge u r hur →
      p ≠ uEdge v q hvq → p ≠ uEdge v r hvr → g p = f p)
    (huv_f : f (uEdge u v huv) = c₀) (huw_f : f (uEdge u w huw) = c₁)
    (hvw_f : f (uEdge v w hvw) = c₁) (hqr_f : f (uEdge q r hqr) = cs)
    (huq_f : f (uEdge u q huq) = c₀) (hur_f : f (uEdge u r hur) = cs)
    (hvq_f : f (uEdge v q hvq) = cs) (hvr_f : f (uEdge v r hvr) = c₁)
    (huq_g : g (uEdge u q huq) = cs) (hur_g : g (uEdge u r hur) = c₁)
    (hvq_g : g (uEdge v q hvq) = c₀) (hvr_g : g (uEdge v r hvr) = cs) :
    LambdaS2.mkQ k V n (⨂ₜ[k] p, g p) = -LambdaS2.mkQ k V n (⨂ₜ[k] p, f p) := by
  have hg_nqr {a m : Fin n} (ham : a ≠ m) (haq : a ≠ q) (har : a ≠ r)
      (hmq : m ≠ q) (hmr : m ≠ r) : g (uEdge a m ham) = f (uEdge a m ham) :=
    hfg _ (uEdge_ne ham huq (·.2 |> hmq) (·.1 |> haq))
      (uEdge_ne ham hur (·.2 |> hmr) (·.1 |> har))
      (uEdge_ne ham hvq (·.2 |> hmq) (·.1 |> haq))
      (uEdge_ne ham hvr (·.2 |> hmr) (·.1 |> har))
  have huv_g := (hg_nqr huv huq hur hvq hvr).trans huv_f
  have hqr_g : g (uEdge q r hqr) = cs :=
    (hfg _ (uEdge_ne hqr huq (·.1.symm |> huq) (·.2.symm |> hur))
      (uEdge_ne hqr hur (·.1.symm |> huq) (·.1 |> hqr))
      (uEdge_ne hqr hvq (·.1.symm |> hvq) (·.2.symm |> hvr))
      (uEdge_ne hqr hvr (·.1.symm |> hvq) (·.1 |> hqr))).trans hqr_f
  let h₁ := uTriUpdate g huv huq hvq cs c₀ c₀
  let h₂ := uTriUpdate h₁ huv hur hvr cs cs c₁
  have hs₁ : LambdaS2.mkQ k V n (⨂ₜ[k] p, g p) = -LambdaS2.mkQ k V n (⨂ₜ[k] p, h₁ p) := by
    have h := mkQ_uTri_three_sum h2 g huv huq hvq c₀ cs
    rw [mkQ_tprod_zero_of_uEdge hvq hvr hqr cs uTriUpdate_yz
        ((uTri_ne_right hur.symm hvr.symm hqr.symm).trans hvr_g)
        ((uTri_ne_right hur.symm hvr.symm hqr.symm).trans hqr_g),
      uTriSelf_of_eq huv huq hvq huv_g huq_g hvq_g, zero_add] at h
    exact eq_neg_of_add_eq_zero_left h
  have hs₂ : LambdaS2.mkQ k V n (⨂ₜ[k] p, h₁ p) = -LambdaS2.mkQ k V n (⨂ₜ[k] p, h₂ p) := by
    have h := mkQ_uTri_three_sum h2 h₁ huv hur hvr cs c₁
    rw [mkQ_tprod_zero_of_uEdge huv huw hvw c₁ uTriUpdate_xy
        ((uTri_ne_right huw.symm hvw.symm hwr).trans ((uTri_ne_right huw.symm hvw.symm hwq).trans
          ((hg_nqr huw huq hur hwq hwr).trans huw_f)))
        ((uTri_ne_right huw.symm hvw.symm hwr).trans ((uTri_ne_right huw.symm hvw.symm hwq).trans
          ((hg_nqr hvw hvq hvr hwq hwr).trans hvw_f))),
      uTriSelf_of_eq huv hur hvr uTriUpdate_xy
        ((uTri_ne_right hur.symm hvr.symm hqr.symm).trans hur_g)
        ((uTri_ne_right hur.symm hvr.symm hqr.symm).trans hvr_g), add_zero, add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hs₃ : LambdaS2.mkQ k V n (⨂ₜ[k] p, h₂ p) =
      -LambdaS2.mkQ k V n (⨂ₜ[k] p, uTriUpdate h₂ huv huq hvq c₀ c₀ cs p) := by
    have h := mkQ_uTri_three_sum h2 h₂ huv huq hvq c₀ cs
    rw [mkQ_tprod_zero_of_uEdge huq hur hqr cs uTriUpdate_xz
        ((uTri_ne_right hur.symm hvr.symm hqr.symm).trans uTriUpdate_xz)
        ((uTri_ne_right hur.symm hvr.symm hqr.symm).trans
          ((uTri_ne_left huq.symm hvq.symm hqr).trans
            ((uTri_ne_right hur.symm hvr.symm hqr.symm).trans hqr_g))),
      uTriSelf_of_eq huv huq hvq uTriUpdate_xy
        ((uTri_ne_right huq.symm hvq.symm hqr).trans uTriUpdate_xz)
        ((uTri_ne_right huq.symm hvq.symm hqr).trans uTriUpdate_yz), add_zero, add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hfin : uTriUpdate h₂ huv huq hvq c₀ c₀ cs = f := by
    ext p
    by_cases hp1 : p = uEdge u v huv; · subst hp1; exact uTriUpdate_xy.trans huv_f.symm
    by_cases hp2 : p = uEdge u q huq; · subst hp2; exact uTriUpdate_xz.trans huq_f.symm
    by_cases hp3 : p = uEdge v q hvq; · subst hp3; exact uTriUpdate_yz.trans hvq_f.symm
    rw [uTriUpdate_of_ne h₂ huv huq hvq c₀ c₀ cs hp1 hp2 hp3]; dsimp only [h₂]
    by_cases hp4 : p = uEdge u r hur; · subst hp4; exact uTriUpdate_xz.trans hur_f.symm
    by_cases hp5 : p = uEdge v r hvr; · subst hp5; exact uTriUpdate_yz.trans hvr_f.symm
    rw [uTriUpdate_of_ne h₁ huv hur hvr cs cs c₁ hp1 hp4 hp5]; dsimp only [h₁]
    rw [uTriUpdate_of_ne g huv huq hvq cs c₀ c₀ hp1 hp2 hp3]; exact hfg p hp2 hp4 hp3 hp5
  rw [hs₁, hs₂, neg_neg, hs₃, hfin]

private def evenV {d : ℕ} (r : Fin d) : Fin (2 * d) := ⟨2 * r.val, by omega⟩
private def oddV {d : ℕ} (r : Fin d) : Fin (2 * d) := ⟨2 * r.val + 1, by omega⟩
private def blkOf {d : ℕ} (u : Fin (2 * d)) : Fin d := ⟨u.val / 2, by omega⟩
private lemma blkOf_evenV {d : ℕ} (r : Fin d) : blkOf (evenV r) = r := by ext; simp [blkOf, evenV]
private lemma blkOf_oddV {d : ℕ} (r : Fin d) : blkOf (oddV r) = r := by
  ext; simp [blkOf, oddV]; omega
private lemma evenV_ne_oddV {d : ℕ} (r s : Fin d) : evenV r ≠ oddV s := by
  simp [Fin.ext_iff, evenV, oddV]; omega
private lemma evenV_lt_oddV {d : ℕ} (r : Fin d) : evenV r < oddV r :=
  Fin.lt_def.mpr (by dsimp [evenV, oddV]; omega)
private lemma oddV_lt_evenV {d : ℕ} {r s : Fin d} (h : r < s) : oddV r < evenV s :=
  Fin.lt_def.mpr (by have := Fin.lt_def.mp h; dsimp [oddV, evenV]; omega)
private lemma eq_evenV_or_oddV {d : ℕ} {u : Fin (2 * d)} {r : Fin d} (hu : blkOf u = r) :
    u = evenV r ∨ u = oddV r := by
  have := congrArg Fin.val hu; dsimp [blkOf] at *
  by_cases he : u.val % 2 = 0
  · exact .inl (Fin.ext (by dsimp [evenV]; omega))
  · exact .inr (Fin.ext (by dsimp [oddV]; omega))
private lemma color_ee {d : ℕ} (r s : Fin d) :
    distinguishedColor (evenV r) (evenV s) = max r s := by
  rcases le_total r s with h | h <;> (rw [distinguishedColor_def]; ext; simp [evenV, h])
private lemma color_oo {d : ℕ} (r s : Fin d) :
    distinguishedColor (oddV r) (oddV s) = max r s := by
  rcases le_total r s with h | h <;> (rw [distinguishedColor_def]; ext; simp [oddV, h]; omega)
private lemma color_eo {d : ℕ} (r s : Fin d) :
    distinguishedColor (evenV r) (oddV s) = min r s := by
  rcases le_total r s with h | h <;>
    (rw [distinguishedColor_def]; ext; simp [evenV, oddV, h]; omega)
private lemma color_oe {d : ℕ} (r s : Fin d) :
    distinguishedColor (oddV r) (evenV s) = min r s := by
  rcases le_total r s with h | h <;>
    (rw [distinguishedColor_def]; ext; simp [evenV, oddV, h]; omega)

private lemma distinguishedTensor_eq_color_tprod {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V) :
    distinguishedTensor b = ⨂ₜ[k] p : sym2LT (2 * d), b (distinguishedColor p.1.1 p.1.2) := by
  rw [distinguishedTensor_def, simpleTensorMatrix_def]; congr 1; ext ⟨⟨u, v⟩, huv⟩
  rw [distinguishedMatrix_def, distinguishedColor_def]; apply congrArg b; ext
  have hle : u.val / 2 ≤ v.val / 2 := Nat.div_le_div_right huv.le
  split_ifs <;> simp [max_eq_right hle, min_eq_left hle]

private lemma permVertex_distinguishedTensor_eq_color_tprod {k V : Type*} [CommSemiring k]
    [AddCommMonoid V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    (σ : Equiv.Perm (Fin (2 * d))) :
    permVertex (k := k) σ (distinguishedTensor b) =
      ⨂ₜ[k] p : sym2LT (2 * d), b (distinguishedColor (σ⁻¹ p.1.1) (σ⁻¹ p.1.2)) := by
  rw [distinguishedTensor_eq_color_tprod, permVertex_tprod]; congr 1; ext p
  rw [sym2LTPerm_symm_apply]; dsimp only
  rcases le_total (σ⁻¹ p.1.1) (σ⁻¹ p.1.2) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, distinguishedColor_comm]

private lemma permVertex_even_swap_distinguished {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V) (i : Fin d) :
    LambdaS2.permVertex (k := k) (V := V) (Equiv.swap (evenV i) (oddV i))
      (LambdaS2.distinguished b) = (-1 : k) ^ (d - 1) • LambdaS2.distinguished b := by
  let σ := Equiv.swap (evenV i) (oddV i)
  have hσ_ei : σ (evenV i) = oddV i := Equiv.swap_apply_left _ _
  have hσ_oi : σ (oddV i) = evenV i := Equiv.swap_apply_right _ _
  let e₀ (p : sym2LT (2 * d)) : V := b (distinguishedColor p.1.1 p.1.2)
  let e₁ (p : sym2LT (2 * d)) : V := b (distinguishedColor (σ p.1.1) (σ p.1.2))
  let isCross (s : Fin d) (p : sym2LT (2 * d)) : Prop :=
    (blkOf p.1.1 = i ∧ blkOf p.1.2 = s) ∨ (blkOf p.1.1 = s ∧ blkOf p.1.2 = i)
  classical
  let fS (S : Finset (Fin d)) (p : sym2LT (2 * d)) : V :=
    if ∃ s ∈ S, isCross s p then e₁ p else e₀ p
  have hσ_out {u : Fin (2 * d)} (hu : blkOf u ≠ i) : σ u = u :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu (h ▸ blkOf_evenV i)) (fun h ↦ hu (h ▸ blkOf_oddV i))
  have hf_all : fS (Finset.univ.erase i) = e₁ := by
    ext ⟨⟨u, v⟩, huv⟩; dsimp only [fS]; split_ifs with hcr; · rfl
    push Not at hcr; dsimp only [e₁, e₀]
    by_cases hu : blkOf u = i <;> by_cases hv : blkOf v = i
    · rcases eq_evenV_or_oddV hu with rfl | rfl <;> rcases eq_evenV_or_oddV hv with rfl | rfl
      · exact absurd huv (lt_irrefl _)
      · rw [hσ_ei, hσ_oi, distinguishedColor_comm]
      · exact absurd (Fin.lt_def.mp huv) (by dsimp [evenV, oddV]; omega)
      · exact absurd huv (lt_irrefl _)
    · exact (hcr (blkOf v) (mem_erase.mpr ⟨hv, mem_univ _⟩) (.inl ⟨hu, rfl⟩)).elim
    · exact (hcr (blkOf u) (mem_erase.mpr ⟨hu, mem_univ _⟩) (.inr ⟨rfl, hv⟩)).elim
    · rw [hσ_out hu, hσ_out hv]
  have hstep : ∀ S : Finset (Fin d), S ⊆ Finset.univ.erase i →
      LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS S p) =
        (-1 : k) ^ #S • LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, e₀ p) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp [fS]
    | insert s S hsS ih =>
      intro hsub; have hsi := (mem_erase.mp (hsub (mem_insert_self s S))).1
      have hSsub := Subset.trans (subset_insert s S) hsub
      have hfS_out {u v : Fin (2 * d)} (huv : u < v)
          (hu : blkOf u = s ∨ blkOf u = i) (hv : blkOf v = s ∨ blkOf v = i) :
          fS S ⟨(u, v), huv⟩ = b (distinguishedColor u v) := by
        refine ite_eq_right_iff.mpr fun ⟨t, htS, hcr⟩ ↦ ?_
        have hti := (mem_erase.mp (hSsub htS)).1; have hts : t ≠ s := fun h' ↦ hsS (h' ▸ htS)
        rcases hu with hu | hu <;> rcases hv with hv | hv <;>
          rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
      have hfS_in {u v : Fin (2 * d)} (huv : u < v) (hcr : isCross s ⟨(u, v), huv⟩) :
          fS (insert s S) ⟨(u, v), huv⟩ = b (distinguishedColor (σ u) (σ v)) :=
        ite_eq_left_iff.mpr fun h ↦ (h ⟨s, mem_insert_self s S, hcr⟩).elim
      have hσ_es := hσ_out (by rw [blkOf_evenV]; exact hsi)
      have hσ_os := hσ_out (by rw [blkOf_oddV]; exact hsi)
      have hblock {r t : Fin d} (hrt : r < t) (hset : (r = s ∧ t = i) ∨ (r = i ∧ t = s)) :
          LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS (insert s S) p) =
            -LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS S p) := by
        have hu := evenV_lt_oddV r; have huv := oddV_lt_evenV hrt; have hv := evenV_lt_oddV t
        have hr : r = s ∨ r = i := hset.elim (·.1 |> Or.inl) (·.1 |> Or.inr)
        have ht : t = s ∨ t = i := hset.elim (·.2 |> Or.inr) (·.2 |> Or.inl)
        have hbe {x : Fin d} (hx : x = s ∨ x = i) : blkOf (evenV x) = s ∨ blkOf (evenV x) = i :=
          hx.imp (blkOf_evenV x).trans (blkOf_evenV x).trans
        have hbo {x : Fin d} (hx : x = s ∨ x = i) : blkOf (oddV x) = s ∨ blkOf (oddV x) = i :=
          hx.imp (blkOf_oddV x).trans (blkOf_oddV x).trans
        refine LambdaS2.fourVertexBlockSwap h2 hu huv hv (b r) (b t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          ?_
        · intro ⟨⟨u, v⟩, huv'⟩ hp1 hp2 hp3 hp4; dsimp only [fS]
          have hns : ¬isCross s ⟨(u, v), huv'⟩ := by
            intro hcr
            have hle : u.val / 2 ≤ v.val / 2 := Nat.div_le_div_right (Fin.lt_def.mp huv').le
            have hrtv := Fin.lt_def.mp hrt
            have ⟨hu1, hv1⟩ : blkOf u = r ∧ blkOf v = t := by
              rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcr with ⟨c1, c2⟩ | ⟨c1, c2⟩
              · have := congrArg Fin.val c1; have := congrArg Fin.val c2
                dsimp [blkOf] at *; omega
              · exact ⟨c1, c2⟩
              · exact ⟨c1, c2⟩
              · have := congrArg Fin.val c1; have := congrArg Fin.val c2
                dsimp [blkOf] at *; omega
            rcases eq_evenV_or_oddV hu1 with rfl | rfl <;>
              rcases eq_evenV_or_oddV hv1 with rfl | rfl
            exacts [hp1 rfl, hp2 rfl, hp3 rfl, hp4 rfl]
          simp [hns]
        · rw [hfS_out hu (hbe hr) (hbo hr), color_eo, min_self]
        · rw [hfS_out hv (hbe ht) (hbo ht), color_eo, min_self]
        · rw [hfS_out _ (hbe hr) (hbe ht), color_ee, max_eq_right hrt.le]
        · rw [hfS_out _ (hbe hr) (hbo ht), color_eo, min_eq_left hrt.le]
        · rw [hfS_out _ (hbo hr) (hbe ht), color_oe, min_eq_left hrt.le]
        · rw [hfS_out _ (hbo hr) (hbo ht), color_oo, max_eq_right hrt.le]
        all_goals
          rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hfS_in _ (.inr ⟨by simp [blkOf_evenV, blkOf_oddV],
              by simp [blkOf_evenV, blkOf_oddV]⟩)]
            simp only [hσ_es, hσ_os, hσ_ei, hσ_oi, color_ee, color_eo, color_oe, color_oo,
              min_eq_left hrt.le, max_eq_right hrt.le]
          · rw [hfS_in _ (.inl ⟨by simp [blkOf_evenV, blkOf_oddV],
              by simp [blkOf_evenV, blkOf_oddV]⟩)]
            simp only [hσ_es, hσ_os, hσ_ei, hσ_oi, color_ee, color_eo, color_oe, color_oo,
              min_eq_left hrt.le, max_eq_right hrt.le]
      have hswap : LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS (insert s S) p) =
          -LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS S p) := by
        rcases lt_or_gt_of_ne hsi with h | h
        exacts [hblock h (.inl ⟨rfl, rfl⟩), hblock h (.inr ⟨rfl, rfl⟩)]
      rw [hswap, ih hSsub, Finset.card_insert_of_notMem hsS, pow_succ', neg_one_mul, neg_smul]
  rw [LambdaS2.distinguished_def, LambdaS2.permVertex_mkQ,
    permVertex_distinguishedTensor_eq_color_tprod, Equiv.swap_inv]
  change LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, e₁ p) = _
  rw [← hf_all, hstep (Finset.univ.erase i) Subset.rfl, Finset.card_erase_of_mem (mem_univ i),
    Finset.card_univ, Fintype.card_fin, ← distinguishedTensor_eq_color_tprod]

private lemma permVertex_odd_swap_distinguished {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    {i : ℕ} (hi : i + 1 < d) :
    let c₀ : Fin d := ⟨i, by omega⟩; let c₁ : Fin d := ⟨i + 1, hi⟩
    LambdaS2.permVertex (k := k) (V := V) (Equiv.swap (oddV c₀) (evenV c₁))
      (LambdaS2.distinguished b) = (-1 : k) ^ (d - 1) • LambdaS2.distinguished b := by
  intro c₀ c₁; have hc₀₁ : c₀ < c₁ := Fin.lt_def.mpr (by dsimp [c₀, c₁]; omega)
  let u₀ := evenV c₀; let u := oddV c₀; let v := evenV c₁; let w := oddV c₁
  have hu₀u := evenV_lt_oddV c₀; have huv := oddV_lt_evenV hc₀₁; have hvw := evenV_lt_oddV c₁
  let σ := Equiv.swap u v
  have hσ_u : σ u = v := Equiv.swap_apply_left u v
  have hσ_v : σ v = u := Equiv.swap_apply_right u v
  let e₀ (p : sym2LT (2 * d)) : V := b (distinguishedColor p.1.1 p.1.2)
  let e₁ (p : sym2LT (2 * d)) : V := b (distinguishedColor (σ p.1.1) (σ p.1.2))
  let isOddCross (s : Fin d) (p : sym2LT (2 * d)) : Prop :=
    ((p.1.1 = u ∨ p.1.1 = v) ∧ blkOf p.1.2 = s) ∨ (blkOf p.1.1 = s ∧ (p.1.2 = u ∨ p.1.2 = v))
  classical
  let fS (S : Finset (Fin d)) (p : sym2LT (2 * d)) : V :=
    if ∃ s ∈ S, isOddCross s p then e₁ p else e₀ p
  let R : Finset (Fin d) := (Finset.univ.erase c₀).erase c₁
  have hσ_fix {z : Fin (2 * d)} (hzu : z ≠ u) (hzv : z ≠ v) : σ z = z :=
    Equiv.swap_apply_of_ne_of_ne hzu hzv
  have hσ_u₀ := hσ_fix (evenV_ne_oddV c₀ c₀) (Fin.ext_iff.not.mpr (by
    change (evenV c₀).val ≠ (evenV c₁).val; simp only [evenV, c₀, c₁]; omega))
  have hσ_w := hσ_fix (Fin.ext_iff.not.mpr (by
    change (oddV c₁).val ≠ (oddV c₀).val; simp only [oddV, c₀, c₁]; omega))
    (evenV_ne_oddV c₁ c₁).symm
  have he₁_self : uTriUpdate e₁ hu₀u.ne (hu₀u.trans huv).ne huv.ne (b c₁) (b c₀) (b c₀) = e₁ := by
    refine uTriSelf_of_eq hu₀u.ne (hu₀u.trans huv).ne huv.ne ?_ ?_ ?_ <;> dsimp only [e₁]
    · rw [uEdge_of_lt hu₀u, hσ_u₀, hσ_u, color_ee, max_eq_right hc₀₁.le]
    · rw [uEdge_of_lt (hu₀u.trans huv), hσ_u₀, hσ_v, color_eo, min_self]
    · rw [uEdge_of_lt huv, hσ_u, hσ_v, color_eo, min_eq_right hc₀₁.le]
  have hz_step1 : LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, uTriUpdate e₁ hu₀u.ne
      (hu₀u.trans huv).ne huv.ne (b c₀) (b c₀) (b c₁) p) = 0 :=
    mkQ_tprod_zero_of_uEdge huv.ne (huv.trans hvw).ne hvw.ne (b c₁) uTriUpdate_yz
      ((uTri_ne_right ((hu₀u.trans huv).trans hvw).ne.symm (huv.trans hvw).ne.symm
        hvw.ne.symm).trans (by dsimp only [e₁]; rw [uEdge_of_lt (huv.trans hvw), hσ_u, hσ_w,
          color_eo, min_self]))
      ((uTri_ne_right ((hu₀u.trans huv).trans hvw).ne.symm (huv.trans hvw).ne.symm
        hvw.ne.symm).trans (by dsimp only [e₁]; rw [uEdge_of_lt hvw, hσ_v, hσ_w, color_oo,
          max_eq_right hc₀₁.le]))
  have hstep1_upd :
      uTriUpdate e₁ hu₀u.ne (hu₀u.trans huv).ne huv.ne (b c₀) (b c₁) (b c₀) = fS R := by
    ext ⟨⟨a, m⟩, ham⟩
    have hnotR {x y : Fin (2 * d)} (hxy : x < y)
        (hx : blkOf x = c₀ ∨ blkOf x = c₁) (hy : blkOf y = c₀ ∨ blkOf y = c₁) :
        fS R ⟨(x, y), hxy⟩ = b (distinguishedColor x y) := by
      refine ite_eq_right_iff.mpr fun ⟨s, hsR, hcr⟩ ↦ ?_
      have hsc₁ := (mem_erase.mp hsR).1; have hsc₀ := (mem_erase.mp (mem_erase.mp hsR).2).1
      rcases hcr with ⟨_, hbm⟩ | ⟨hba, _⟩ <;> [rcases hy with h | h; rcases hx with h | h] <;>
        simp_all
    by_cases hp1 : (⟨(a, m), ham⟩ : sym2LT (2 * d)) = uEdge u₀ u hu₀u.ne
    · rw [hp1, uTriUpdate_xy, uEdge_of_lt hu₀u,
        hnotR hu₀u (.inl (blkOf_evenV c₀)) (.inl (blkOf_oddV c₀)), color_eo, min_self]
    by_cases hp2 : (⟨(a, m), ham⟩ : sym2LT (2 * d)) = uEdge u₀ v (hu₀u.trans huv).ne
    · rw [hp2, uTriUpdate_xz, uEdge_of_lt (hu₀u.trans huv),
        hnotR (hu₀u.trans huv) (.inl (blkOf_evenV c₀)) (.inr (blkOf_evenV c₁)), color_ee,
        max_eq_right hc₀₁.le]
    by_cases hp3 : (⟨(a, m), ham⟩ : sym2LT (2 * d)) = uEdge u v huv.ne
    · rw [hp3, uTriUpdate_yz, uEdge_of_lt huv,
        hnotR huv (.inl (blkOf_oddV c₀)) (.inr (blkOf_evenV c₁)), color_oe, min_eq_left hc₀₁.le]
    rw [uTriUpdate_of_ne e₁ hu₀u.ne (hu₀u.trans huv).ne huv.ne (b c₀) (b c₁) (b c₀) hp1 hp2 hp3]
    dsimp only [fS]; split_ifs with hcr; · rfl
    push Not at hcr; dsimp only [e₁, e₀]; have hlt : a.val < m.val := ham
    have hnot_blk {x : Fin (2 * d)} (hx : ¬(blkOf x = c₀ ∨ blkOf x = c₁)) : blkOf x ∈ R :=
      mem_erase.mpr ⟨fun h ↦ hx (.inr h), mem_erase.mpr ⟨fun h ↦ hx (.inl h), mem_univ _⟩⟩
    by_cases hauv : a = u ∨ a = v
    · have hm : blkOf m = c₀ ∨ blkOf m = c₁ := by
        by_contra hn; exact hcr (blkOf m) (hnot_blk hn) (.inl ⟨hauv, rfl⟩)
      have hmw : m = w := by
        rcases eq_evenV_or_oddV (rfl : blkOf m = blkOf m) with hm' | hm' <;>
          rcases hm with hm | hm <;> rw [hm] at hm' <;> rcases hauv with rfl | rfl
        · exact absurd hlt (by rw [hm']; dsimp only [u, evenV]; omega)
        · exact absurd hlt (by rw [hm']; dsimp only [v, evenV, c₀, c₁]; omega)
        · exact absurd (by subst hm'; exact (uEdge_of_lt huv).symm) hp3
        · exact absurd hlt (by rw [hm']; dsimp only [v, evenV]; omega)
        · exact absurd hlt (by rw [hm']; dsimp only [u, oddV]; omega)
        · exact absurd hlt (by rw [hm']; dsimp only [v, evenV, oddV, c₀, c₁]; omega)
        · exact hm'
        · exact hm'
      subst hmw; rcases hauv with rfl | rfl
      · rw [hσ_u, hσ_w, color_eo, color_oo, min_self, max_eq_right hc₀₁.le]
      · rw [hσ_v, hσ_w, color_oo, color_eo, min_self, max_eq_right hc₀₁.le]
    · by_cases hmuv : m = u ∨ m = v
      · have ha : blkOf a = c₀ ∨ blkOf a = c₁ := by
          by_contra hn; exact hcr (blkOf a) (hnot_blk hn) (.inr ⟨rfl, hmuv⟩)
        exfalso
        rcases eq_evenV_or_oddV (rfl : blkOf a = blkOf a) with ha' | ha' <;>
          rcases ha with ha | ha <;> rw [ha] at ha' <;> rcases hmuv with rfl | rfl
        · exact hp1 (by subst ha'; exact (uEdge_of_lt hu₀u).symm)
        · exact hp2 (by subst ha'; exact (uEdge_of_lt (hu₀u.trans huv)).symm)
        · exact absurd hlt (by rw [ha']; dsimp only [u, evenV, oddV, c₀, c₁]; omega)
        · exact absurd hlt (by rw [ha']; dsimp only [v, evenV]; omega)
        · exact absurd hlt (by rw [ha']; dsimp only [u, oddV]; omega)
        · exact hp3 (by subst ha'; exact (uEdge_of_lt huv).symm)
        · exact absurd hlt (by rw [ha']; dsimp only [u, oddV, c₀, c₁]; omega)
        · exact absurd hlt (by rw [ha']; dsimp only [v, evenV, oddV]; omega)
      · push Not at hauv hmuv; rw [hσ_fix hauv.1 hauv.2, hσ_fix hmuv.1 hmuv.2]
  have hstep1 : LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, e₁ p) =
      -LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS R p) := by
    have hs := mkQ_uTri_three_sum h2 e₁ hu₀u.ne (hu₀u.trans huv).ne huv.ne (b c₀) (b c₁)
    rw [hz_step1, zero_add, hstep1_upd, he₁_self] at hs; exact eq_neg_of_add_eq_zero_right hs
  have hstep2 : ∀ S : Finset (Fin d), S ⊆ R →
      LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS S p) =
        (-1 : k) ^ #S • LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, e₀ p) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp [fS]
    | insert s S hsS ih =>
      intro hsub; have hsR := hsub (mem_insert_self s S)
      have hsc₁ := (mem_erase.mp hsR).1; have hsc₀ := (mem_erase.mp (mem_erase.mp hsR).2).1
      have hSsub := Subset.trans (subset_insert s S) hsub
      have hfS_out {a m : Fin (2 * d)} (ham : a ≠ m)
          (ha : blkOf a = s ∨ blkOf a = c₀ ∨ blkOf a = c₁)
          (hm : blkOf m = s ∨ blkOf m = c₀ ∨ blkOf m = c₁) :
          fS S (uEdge a m ham) = b (distinguishedColor a m) := by
        have hcol : e₀ (uEdge a m ham) = b (distinguishedColor a m) := by
          rcases ham.lt_or_gt with h | h
          · rw [uEdge_of_lt h]
          · rw [uEdge_symm ham, uEdge_of_lt h]; dsimp only [e₀]; rw [distinguishedColor_comm]
        refine (ite_eq_right_iff.mpr fun ⟨t, htS, hcr⟩ ↦ ?_).trans hcol
        have htR := hSsub htS; have htc₁ := (mem_erase.mp htR).1
        have htc₀ := (mem_erase.mp (mem_erase.mp htR).2).1
        have hts : t ≠ s := fun h' ↦ hsS (h' ▸ htS)
        rcases ham.lt_or_gt with h | h <;>
          [rw [uEdge_of_lt h] at hcr; rw [uEdge_symm ham, uEdge_of_lt h] at hcr] <;>
          rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases ha with _ | _ | _ <;>
          rcases hm with _ | _ | _ <;> simp_all
      have hfS_in {a m : Fin (2 * d)} (ham : a ≠ m) (hauv : a = u ∨ a = v) (hm : blkOf m = s) :
          fS (insert s S) (uEdge a m ham) = b (distinguishedColor (σ a) (σ m)) := by
        have hcr : isOddCross s (uEdge a m ham) := by
          rcases ham.lt_or_gt with h | h
          · rw [uEdge_of_lt h]; exact .inl ⟨hauv, hm⟩
          · rw [uEdge_symm ham, uEdge_of_lt h]; exact .inr ⟨hm, hauv⟩
        have hcol : e₁ (uEdge a m ham) = b (distinguishedColor (σ a) (σ m)) := by
          rcases ham.lt_or_gt with h | h
          · rw [uEdge_of_lt h]
          · rw [uEdge_symm ham, uEdge_of_lt h]; dsimp only [e₁]; rw [distinguishedColor_comm]
        exact (ite_eq_left_iff.mpr fun h ↦ (h ⟨s, mem_insert_self s S, hcr⟩).elim).trans hcol
      have hσ_es := hσ_fix (evenV_ne_oddV s c₀) (Fin.ext_iff.not.mpr (by
        change (evenV s).val ≠ (evenV c₁).val
        have := Fin.val_ne_of_ne hsc₁; simp only [evenV, c₁] at this ⊢; omega))
      have hσ_os := hσ_fix (Fin.ext_iff.not.mpr (by
        change (oddV s).val ≠ (oddV c₀).val
        have := Fin.val_ne_of_ne hsc₀; simp only [oddV, c₀] at this ⊢; omega))
        (evenV_ne_oddV c₁ s).symm
      have hne_blk {z y : Fin (2 * d)} (h : blkOf z ≠ blkOf y) : z ≠ y := fun e ↦ h (e ▸ rfl)
      have hstep_qr (q r : Fin (2 * d)) (hbq : blkOf q = s) (hbr : blkOf r = s) (hqr : q ≠ r)
          (hσq : σ q = q) (hσr : σ r = r) (huq_c : distinguishedColor u q = c₀)
          (hur_c : distinguishedColor u r = s) (hvq_c : distinguishedColor v q = s)
          (hvr_c : distinguishedColor v r = c₁) :
          LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS (insert s S) p) =
            -LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS S p) := by
        have hne {z : Fin (2 * d)} (hbz : blkOf z = s) : u ≠ z ∧ v ≠ z ∧ w ≠ z :=
          ⟨hne_blk (by rw [blkOf_oddV, hbz]; exact hsc₀.symm),
           hne_blk (by rw [blkOf_evenV, hbz]; exact hsc₁.symm),
           hne_blk (by rw [blkOf_oddV, hbz]; exact hsc₁.symm)⟩
        have hcol_qr : distinguishedColor q r = s := by
          rcases eq_evenV_or_oddV hbq with rfl | rfl <;>
            rcases eq_evenV_or_oddV hbr with rfl | rfl
          exacts [(hqr rfl).elim, color_eo s s ▸ min_self s,
            color_oe s s ▸ min_self s, (hqr rfl).elim]
        refine oddBlockRestore h2 huv.ne (huv.trans hvw).ne hvw.ne (hne hbq).1 (hne hbr).1
          (hne hbq).2.1 (hne hbr).2.1 (hne hbq).2.2 (hne hbr).2.2 hqr (b c₀) (b c₁) (b s)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro ⟨⟨a, m⟩, ham⟩ hp1 hp2 hp3 hp4; dsimp only [fS]
          have hp_eq : (⟨(a, m), ham⟩ : sym2LT (2 * d)) = uEdge a m ham.ne :=
            (uEdge_of_lt ham).symm
          have hqr_set (z : Fin (2 * d)) (hz : blkOf z = s) : z = q ∨ z = r := by
            rcases eq_evenV_or_oddV hbq with rfl | rfl <;>
              rcases eq_evenV_or_oddV hbr with rfl | rfl <;>
              rcases eq_evenV_or_oddV hz with rfl | rfl
            all_goals first | exact (hqr rfl).elim | exact .inl rfl | exact .inr rfl
          have hns : ¬isOddCross s ⟨(a, m), ham⟩ := by
            rintro (⟨hauv, hbm⟩ | ⟨hba, hmuv⟩)
            · rcases hauv with rfl | rfl <;> rcases hqr_set m hbm with rfl | rfl
              exacts [hp1 hp_eq, hp2 hp_eq, hp3 hp_eq, hp4 hp_eq]
            · rcases hmuv with rfl | rfl <;> rcases hqr_set a hba with rfl | rfl
              exacts [hp1 (hp_eq.trans (uEdge_symm _)), hp2 (hp_eq.trans (uEdge_symm _)),
                hp3 (hp_eq.trans (uEdge_symm _)), hp4 (hp_eq.trans (uEdge_symm _))]
          simp [hns]
        · rw [hfS_out _ (.inr (.inl (blkOf_oddV c₀))) (.inr (.inr (blkOf_evenV c₁))), color_oe,
            min_eq_left hc₀₁.le]
        · rw [hfS_out _ (.inr (.inl (blkOf_oddV c₀))) (.inr (.inr (blkOf_oddV c₁))), color_oo,
            max_eq_right hc₀₁.le]
        · rw [hfS_out _ (.inr (.inr (blkOf_evenV c₁))) (.inr (.inr (blkOf_oddV c₁))), color_eo,
            min_self]
        · rw [hfS_out _ (.inl hbq) (.inl hbr), hcol_qr]
        · rw [hfS_out _ (.inr (.inl (blkOf_oddV c₀))) (.inl hbq), huq_c]
        · rw [hfS_out _ (.inr (.inl (blkOf_oddV c₀))) (.inl hbr), hur_c]
        · rw [hfS_out _ (.inr (.inr (blkOf_evenV c₁))) (.inl hbq), hvq_c]
        · rw [hfS_out _ (.inr (.inr (blkOf_evenV c₁))) (.inl hbr), hvr_c]
        · rw [hfS_in _ (.inl rfl) hbq, hσ_u, hσq, hvq_c]
        · rw [hfS_in _ (.inl rfl) hbr, hσ_u, hσr, hvr_c]
        · rw [hfS_in _ (.inr rfl) hbq, hσ_v, hσq, huq_c]
        · rw [hfS_in _ (.inr rfl) hbr, hσ_v, hσr, hur_c]
      have hswap : LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS (insert s S) p) =
          -LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, fS S p) := by
        have h0 := Fin.ext_iff.not.mp hsc₀; have h1 := Fin.ext_iff.not.mp hsc₁
        dsimp [c₀, c₁] at h0 h1
        rcases (by omega : s.val < i ∨ i + 1 < s.val) with h | h
        · have hs : s < c₀ := Fin.lt_def.mpr h
          exact hstep_qr (oddV s) (evenV s) (blkOf_oddV s) (blkOf_evenV s)
            (evenV_ne_oddV s s).symm hσ_os hσ_es (by rw [color_oo, max_eq_left hs.le])
            (by rw [color_oe, min_eq_right hs.le])
            (by rw [color_eo, min_eq_right (hs.trans hc₀₁).le])
            (by rw [color_ee, max_eq_left (hs.trans hc₀₁).le])
        · have hs : c₁ < s := Fin.lt_def.mpr h
          exact hstep_qr (evenV s) (oddV s) (blkOf_evenV s) (blkOf_oddV s)
            (evenV_ne_oddV s s) hσ_es hσ_os (by rw [color_oe, min_eq_left (hc₀₁.trans hs).le])
            (by rw [color_oo, max_eq_right (hc₀₁.trans hs).le])
            (by rw [color_ee, max_eq_right hs.le]) (by rw [color_eo, min_eq_left hs.le])
      rw [hswap, ih hSsub, Finset.card_insert_of_notMem hsS, pow_succ', neg_one_mul, neg_smul]
  have hcardR : #R = d - 2 := by
    rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hc₀₁.ne.symm, mem_univ _⟩),
      Finset.card_erase_of_mem (mem_univ c₀), Finset.card_univ, Fintype.card_fin]; omega
  rw [LambdaS2.distinguished_def, LambdaS2.permVertex_mkQ,
    permVertex_distinguishedTensor_eq_color_tprod, Equiv.swap_inv]
  change LambdaS2.mkQ k V (2 * d) (⨂ₜ[k] p, e₁ p) = _
  rw [hstep1, hstep2 R Subset.rfl, hcardR, ← distinguishedTensor_eq_color_tprod,
    ← neg_one_smul k (_ • _), smul_smul, ← pow_succ', show d - 2 + 1 = d - 1 by omega]

namespace LambdaS2

/-- Action of any vertex permutation $\sigma \in S_{2d}$ on the distinguished element $E_d$. -/
theorem permVertex_distinguished {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    (σ : Equiv.Perm (Fin (2 * d))) :
    permVertex (k := k) (V := V) σ (distinguished b) =
      (Equiv.Perm.sign σ : k) ^ (d - 1) • distinguished b := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hσ : σ = 1 := Equiv.ext fun x ↦ Fin.elim0 x; subst hσ; simp
  rcases eq_or_ne d 1 with rfl | hd1
  · have : Subsingleton (sym2LT 2) := ⟨fun ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ ↦ by
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        first | exact absurd h₁ (by decide) | exact absurd h₂ (by decide) | rfl⟩
    have hperm : sym2LTPerm σ = Equiv.refl _ := Equiv.ext fun _ ↦ Subsingleton.elim _ _
    rw [distinguished_def, permVertex_mkQ, Papers.arxiv_2102_09422.permVertex_def, hperm,
      PiTensorProduct.reindex_refl]; simp
  let P (π : Equiv.Perm (Fin (2 * d))) : Prop :=
    permVertex (k := k) (V := V) π (distinguished b) =
      (Equiv.Perm.sign π : k) ^ (d - 1) • distinguished b
  have hmul (π₁ π₂ : Equiv.Perm (Fin (2 * d))) (h₁ : P π₁) (h₂ : P π₂) : P (π₁ * π₂) := by
    dsimp only [P] at h₁ h₂ ⊢
    rw [LinearEquiv.congr_fun (permVertex_mul (k := k) (V := V) π₁ π₂) (distinguished b),
      LinearEquiv.trans_apply, h₂, map_smul, h₁, smul_smul, map_mul, Units.val_mul,
      Int.cast_mul, mul_pow, mul_comm ((Equiv.Perm.sign π₂ : k) ^ (d - 1))]
  have hadj (m : ℕ) (hm : m + 1 < 2 * d) : P (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩) := by
    dsimp only [P]
    rw [Equiv.Perm.sign_swap (Fin.ext_iff.not.mpr (by dsimp; omega) :
      (⟨m, by omega⟩ : Fin (2 * d)) ≠ ⟨m + 1, hm⟩)]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rcases Nat.even_or_odd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i < d := by omega
      rw [show (⟨i + i, by omega⟩ : Fin (2 * d)) = evenV ⟨i, hi⟩ from
          Fin.ext (by dsimp [evenV]; omega),
        show (⟨i + i + 1, hm⟩ : Fin (2 * d)) = oddV ⟨i, hi⟩ from Fin.ext (by dsimp [oddV]; omega)]
      exact permVertex_even_swap_distinguished h2 b ⟨i, hi⟩
    · have hi : i + 1 < d := by omega
      rw [show (⟨2 * i + 1, by omega⟩ : Fin (2 * d)) = oddV ⟨i, by omega⟩ from Fin.ext rfl,
        show (⟨2 * i + 1 + 1, hm⟩ : Fin (2 * d)) = evenV ⟨i + 1, hi⟩ from
          Fin.ext (by dsimp [evenV]; omega)]
      exact permVertex_odd_swap_distinguished h2 b hi
  have hswap_gap (gap : ℕ) : ∀ (x y : Fin (2 * d)), x < y → y.val - x.val = gap →
      P (Equiv.swap x y) := by
    induction gap using Nat.strong_induction_on with
    | ind gap ih =>
      intro x y hxy hgap; have hxy_val := Fin.lt_def.mp hxy; have hy_lt := y.isLt
      by_cases h1 : gap ≤ 1
      · have hym : x.val + 1 < 2 * d := by omega
        rw [show y = ⟨x.val + 1, hym⟩ from Fin.ext (by dsimp; omega)]; exact hadj x.val hym
      · let z : Fin (2 * d) := ⟨y.val - 1, by omega⟩
        have hxz : x < z := Fin.lt_def.mpr (by dsimp [z]; omega)
        have hzy : z < y := Fin.lt_def.mpr (by dsimp [z]; omega)
        have hconj : Equiv.swap x y = Equiv.swap z y * Equiv.swap x z * Equiv.swap z y := by
          ext w; simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
          split_ifs <;> simp_all [hxy.ne, hxz.ne, hzy.ne, hxy.ne.symm, hxz.ne.symm, hzy.ne.symm]
        rw [hconj]
        exact hmul _ _ (hmul _ _ (ih 1 (by omega) z y hzy (by dsimp [z]; omega))
          (ih (z.val - x.val) (by dsimp [z]; omega) x z hxz rfl))
          (ih 1 (by omega) z y hzy (by dsimp [z]; omega))
  refine Equiv.Perm.swap_induction_on σ (by simp) fun f x y hne hf ↦ hmul _ _ ?_ hf
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hswap_gap (y.val - x.val) x y hlt rfl
  · rw [Equiv.swap_comm]; exact hswap_gap (x.val - y.val) y x hgt rfl

/-- Field specialization of `permVertex_distinguished` when `ringChar k ≠ 2`. -/
theorem permVertex_distinguished_of_ringChar_ne_two {k V : Type*} [Field k]
    (hchar2 : ringChar k ≠ 2) [AddCommGroup V] [Module k V] {d : ℕ}
    (b : Module.Basis (Fin d) k V) (σ : Equiv.Perm (Fin (2 * d))) :
    permVertex (k := k) (V := V) σ (distinguished b) =
      (Equiv.Perm.sign σ : k) ^ (d - 1) • distinguished b :=
  permVertex_distinguished (isUnit_two_of_ringChar_ne hchar2) b σ

end LambdaS2

end FourVertexAndPermVertex

section PrescribedEntryRepresentative

/-- Every pair `p : sym2LT (2 * d)` and basis index `c : Fin d` is realized at `p` by a
homogeneous cycle-free `d`-edge partition whose generator in `LambdaS2` equals `distinguished b`. -/
theorem exists_homCycleFree_partitionGen_eq_distinguished {k V : Type*} [CommRing k]
    (h2 : IsUnit (2 : k)) [AddCommGroup V] [Module k V] {d : ℕ}
    (b : Module.Basis (Fin d) k V) (p : sym2LT (2 * d)) (c : Fin d) :
    ∃ P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d,
      P.1.toEdgeLabeling ((edgeEquivSym2LT (2 * d)).symm p) = c ∧
        LambdaS2.partitionGen b P.1 = LambdaS2.distinguished b := by
  have hd_pos : 0 < d := c.pos
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨distinguishedPartition 1, ?_, (LambdaS2.distinguished_eq_partitionGen b).symm⟩
    have hc0 : c = 0 := Subsingleton.elim _ _
    rcases p with ⟨⟨a, m⟩, ham⟩
    fin_cases a <;> fin_cases m <;>
      first | exact absurd ham (by decide) | (subst hc0; simp [distinguishedColor_def])
  · have hd2 : 2 ≤ d := by omega
    let x₀ := evenV c; let y₀ := oddV c; have hp_ne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    let π₁ := Equiv.swap x₀ p.1.1; let y₁ := π₁ y₀
    have hy₁ : y₁ ≠ p.1.1 := by
      dsimp only [y₁]; rw [← Equiv.swap_apply_left x₀ p.1.1]
      exact π₁.injective.ne (evenV_ne_oddV c c).symm
    let σ₀ := Equiv.swap y₁ p.1.2 * π₁
    have hσ₀_x : σ₀ x₀ = p.1.1 := by simp [σ₀, π₁, Equiv.swap_apply_of_ne_of_ne hy₁.symm hp_ne]
    have hσ₀_y : σ₀ y₀ = p.1.2 := by simp [σ₀, y₁]
    let S : Finset (Fin (2 * d)) := Finset.univ \ {p.1.1, p.1.2}
    have hcardS : 1 < #S := by
      have := Finset.card_le_two (a := p.1.1) (b := p.1.2)
      have hsub : #S = 2 * d - #({p.1.1, p.1.2} : Finset (Fin (2 * d))) := by simp [S, card_sdiff]
      omega
    obtain ⟨u, huS, v, hvS, huv⟩ := Finset.one_lt_card.mp hcardS
    have ⟨hu1, hu2⟩ : u ≠ p.1.1 ∧ u ≠ p.1.2 := by simpa [S] using huS
    have ⟨hv1, hv2⟩ : v ≠ p.1.1 ∧ v ≠ p.1.2 := by simpa [S] using hvS
    let σ := if Equiv.Perm.sign σ₀ = 1 then σ₀ else Equiv.swap u v * σ₀
    have hσ_x : σ x₀ = p.1.1 := by
      dsimp only [σ]; split_ifs
      exacts [hσ₀_x, by simp [hσ₀_x, Equiv.swap_apply_of_ne_of_ne hu1.symm hv1.symm]]
    have hσ_y : σ y₀ = p.1.2 := by
      dsimp only [σ]; split_ifs
      exacts [hσ₀_y, by simp [hσ₀_y, Equiv.swap_apply_of_ne_of_ne hu2.symm hv2.symm]]
    have hσ_sign : Equiv.Perm.sign σ = 1 := by
      dsimp only [σ]; split_ifs with hs
      · exact hs
      · rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h1 | hm1
        · exact (hs h1).elim
        · rw [map_mul, Equiv.Perm.sign_swap huv, hm1]; decide
    let P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d :=
      (σ, (1 : Equiv.Perm (Fin d))) • distinguishedPartition d
    have hP1 : P.1 = (distinguishedPartition d).1.permVertexTop σ := by simp [P]
    refine ⟨P, ?_, ?_⟩
    · rw [hP1, EdgePartition.permVertexTop_toEdgeLabeling, ← sym2LTPerm_symm_eq,
        edgeEquivSym2LT_symm_apply, sym2LTPerm_symm_apply, distinguishedPartition_toEdgeLabeling]
      have hx := Equiv.Perm.inv_eq_iff_eq.mpr hσ_x.symm
      have hy := Equiv.Perm.inv_eq_iff_eq.mpr hσ_y.symm
      have hxy := evenV_lt_oddV c
      simp [hx, hy, min_eq_left hxy.le, max_eq_right hxy.le, x₀, y₀, color_eo]
    · rw [hP1, ← LambdaS2.permVertex_partitionGen, ← LambdaS2.distinguished_eq_partitionGen,
        LambdaS2.permVertex_distinguished h2 b σ, hσ_sign]; simp

/-- Field specialization of `exists_homCycleFree_partitionGen_eq_distinguished` when
`ringChar K ≠ 2`. -/
theorem exists_homCycleFree_partitionGen_eq_distinguished_of_ringChar_ne_two {K W : Type*}
    [Field K] (hchar2 : ringChar K ≠ 2) [AddCommGroup W] [Module K W] {d : ℕ}
    (b : Module.Basis (Fin d) K W) (p : sym2LT (2 * d)) (c : Fin d) :
    ∃ P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d,
      P.1.toEdgeLabeling ((edgeEquivSym2LT (2 * d)).symm p) = c ∧
        LambdaS2.partitionGen b P.1 = LambdaS2.distinguished b :=
  exists_homCycleFree_partitionGen_eq_distinguished (isUnit_two_of_ringChar_ne hchar2) b p c

/-- Matrix-entry formulation of `exists_homCycleFree_partitionGen_eq_distinguished`: for any
`i < j` in `Fin (2 * d)` and `c : Fin d`, there exists a partition-basis simple tensor
representing `distinguished b` whose `(i, j)`-entry equals `b c`. -/
theorem exists_simpleTensorMatrix_eq_distinguished {k V : Type*} [CommRing k]
    (h2 : IsUnit (2 : k)) [AddCommGroup V] [Module k V] {d : ℕ}
    (b : Module.Basis (Fin d) k V) {i j : Fin (2 * d)} (hij : i < j) (c : Fin d) :
    ∃ M : ∀ r s : Fin (2 * d), r < s → V,
      simpleTensorMatrix (k := k) M ∈ Set.range (partitionTensor b (n := 2 * d)) ∧
        M i j hij = b c ∧
        LambdaS2.mkQ k V (2 * d) (simpleTensorMatrix (k := k) M) = LambdaS2.distinguished b := by
  obtain ⟨P, hcol, hgen⟩ :=
    exists_homCycleFree_partitionGen_eq_distinguished h2 b ⟨(i, j), hij⟩ c
  refine ⟨fun r s hrs ↦ b (P.1.toEdgeLabeling ⟨s(r, s), ne_of_lt hrs⟩),
    ⟨P.1, partitionTensor_eq_simpleTensorMatrix b P.1⟩, ?_, ?_⟩
  · exact congrArg b (by simpa using hcol)
  · rwa [← partitionTensor_eq_simpleTensorMatrix, ← LambdaS2.partitionGen_def]

/-- Field specialization of `exists_simpleTensorMatrix_eq_distinguished` when `ringChar K ≠ 2`. -/
theorem exists_simpleTensorMatrix_eq_distinguished_of_ringChar_ne_two {K W : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup W] [Module K W] {d : ℕ}
    (b : Module.Basis (Fin d) K W) {i j : Fin (2 * d)} (hij : i < j) (c : Fin d) :
    ∃ M : ∀ r s : Fin (2 * d), r < s → W,
      simpleTensorMatrix (k := K) M ∈ Set.range (partitionTensor b (n := 2 * d)) ∧
        M i j hij = b c ∧
        LambdaS2.mkQ K W (2 * d) (simpleTensorMatrix (k := K) M) = LambdaS2.distinguished b :=
  exists_simpleTensorMatrix_eq_distinguished (isUnit_two_of_ringChar_ne hchar2) b hij c

end PrescribedEntryRepresentative

end Papers.arxiv_2102_09422
