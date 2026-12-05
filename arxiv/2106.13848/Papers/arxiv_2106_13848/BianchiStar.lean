module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Klatt, "A Generalization of Thorpe's
   Inequality", arXiv:2106.13848, https://arxiv.org/abs/2106.13848. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.DoubleForm.HodgeStar
public import PaperLib.LinearAlgebra.ExteriorPower.Coproduct
public import Papers.arxiv_2106_13848.CurvatureSplittings
public import Papers.arxiv_2106_13848.AntisymmBianchi

import PaperLib.LinearAlgebra.Alternating.DoubleForm.Bianchi
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# The Bianchi Operator and the Bianchi–Star Identity

Lean 4 formalization (under standard Lean axioms) of Section 4.2 (*The Bianchi-Star Identity*) of
Brian Klatt, *A Generalization of Thorpe's Inequality* (`main.tex`,
`arXiv:2106.13848v1`, lines 301–372): `bianchiOp`, `\eqref{BianchiBasis}`, compatibility with
`bianchiSum`, graded derivation `bianchiOp_wedge`, Proposition `\eqref{BianchiStar}`
(`t * b = (-1)^(p+q-1) b * t`), `* R^k` corollaries, and `ℝ⁴`/`S⁴` witnesses.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13848

open Bundle FiberBundle Module exteriorPower DifferentialGeometry
open PaperLib (SymDoubleTwoForm)
open scoped ContDiff Manifold RealInnerProductSpace TensorProduct

/-! ### Section 4.2: Basis-Free Bianchi Operator and Basis Formula -/

section BianchiOperator

/-- Basis-free algebraic Bianchi operator
`DoubleForm R V p (q + 1) →ₗ[R] DoubleForm R V (p + 1) q`. -/
def bianchiOp {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (p q : ℕ) :
    DifferentialGeometry.DoubleForm R V p (q + 1) →ₗ[R]
      DifferentialGeometry.DoubleForm R V (p + 1) q :=
  let coprodR := exteriorPower.coprod R V 1 q ∘ₗ (LinearEquiv.ofEq (⋀[R]^(q + 1) V)
    (⋀[R]^(1 + q) V) (congrArg (fun k ↦ ⋀[R]^k V) (Nat.add_comm q 1))).toLinearMap
  let wedgeL := (LinearEquiv.ofEq (⋀[R]^(1 + p) V) (⋀[R]^(p + 1) V)
    (congrArg (fun k ↦ ⋀[R]^k V) (Nat.add_comm 1 p))).toLinearMap ∘ₗ
    TensorProduct.lift (exteriorPower.wedge R V 1 p).flip
  (-1 : R) • ((LinearMap.rTensor (⋀[R]^q V) wedgeL) ∘ₗ (TensorProduct.assoc R (⋀[R]^p V)
    (⋀[R]^1 V) (⋀[R]^q V)).symm.toLinearMap ∘ₗ LinearMap.lTensor (⋀[R]^p V) coprodR)

/-- Definitional unfolding of `bianchiOp`. -/
theorem bianchiOp_def {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (p q : ℕ) :
    (bianchiOp p q : DifferentialGeometry.DoubleForm R V p (q + 1) →ₗ[R]
        DifferentialGeometry.DoubleForm R V (p + 1) q) =
      (-1 : R) • ((LinearMap.rTensor (⋀[R]^q V) ((LinearEquiv.ofEq (⋀[R]^(1 + p) V)
          (⋀[R]^(p + 1) V) (congrArg (fun k ↦ ⋀[R]^k V) (Nat.add_comm 1 p))).toLinearMap ∘ₗ
          TensorProduct.lift (exteriorPower.wedge R V 1 p).flip)) ∘ₗ
        (TensorProduct.assoc R (⋀[R]^p V) (⋀[R]^1 V) (⋀[R]^q V)).symm.toLinearMap ∘ₗ
        LinearMap.lTensor (⋀[R]^p V) (exteriorPower.coprod R V 1 q ∘ₗ
          (LinearEquiv.ofEq (⋀[R]^(q + 1) V) (⋀[R]^(1 + q) V)
            (congrArg (fun k ↦ ⋀[R]^k V) (Nat.add_comm q 1))).toLinearMap)) := by rfl

/-- Degree-transport compatibility for `bianchiOp`. -/
theorem bianchiOp_ofEq {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (T : DifferentialGeometry.DoubleForm R V p₁ (q₁ + 1)) :
    bianchiOp p₂ q₂ (BiForm.ofEq hp (congrArg (· + 1) hq) T) =
      BiForm.ofEq (congrArg (· + 1) hp) hq (bianchiOp p₁ q₁ T) := by subst hp hq; simp

private abbrev DF := DifferentialGeometry.DoubleForm
private abbrev extEq {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {a b : ℕ}
    (h : a = b) : ⋀[R]^a V ≃ₗ[R] ⋀[R]^b V := LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· V) h)

section
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private lemma doubleForm_ind {p q : ℕ} {P : DF R V p q → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (c : R) x, P x → P (c • x))
    (pure : ∀ u v, P (ιMulti R p u ⊗ₜ[R] ιMulti R q v)) (T : DF R V p q) : P T := by
  induction T using TensorProduct.inductionOn with
  | add _ _ hx hy => exact add _ _ hx hy
  | tmul a b =>
    have ha : a ∈ Submodule.span R (Set.range (ιMulti R p)) := ιMulti_span R p V ▸ trivial
    induction ha using Submodule.span_induction generalizing b with
    | zero => simpa using zero
    | add _ _ _ _ h₁ h₂ => simpa [TensorProduct.add_tmul] using add _ _ (h₁ b) (h₂ b)
    | smul c _ _ h => simpa [TensorProduct.smul_tmul'] using smul c _ (h b)
    | mem _ hu =>
      obtain ⟨u, rfl⟩ := hu
      have hb : b ∈ Submodule.span R (Set.range (ιMulti R q)) := ιMulti_span R q V ▸ trivial
      induction hb using Submodule.span_induction with
      | zero => simpa using zero
      | add _ _ _ _ h₁ h₂ => simpa [TensorProduct.tmul_add] using add _ _ h₁ h₂
      | smul c _ _ h => simpa [TensorProduct.tmul_smul] using smul c _ h
      | mem _ hv => obtain ⟨v, rfl⟩ := hv; exact pure u v

private lemma cons_append_one_eq {α : Type*} (x : α) {n : ℕ} (u : Fin n → α) :
    Fin.append ![x] u ∘ Fin.cast (Nat.add_comm n 1) = Fin.cons x u := by
  ext k; cases k using Fin.cases with
  | zero =>
    have h0 : Fin.cast (Nat.add_comm n 1) (0 : Fin (n + 1)) = Fin.castAdd n (0 : Fin 1) :=
      Fin.ext rfl
    simp only [Function.comp_apply, Fin.cons_zero, h0, Fin.append_left]; rfl
  | succ i =>
    have hs : Fin.cast (Nat.add_comm n 1) i.succ = Fin.natAdd 1 i :=
      Fin.ext (Nat.add_comm _ _)
    simp only [Function.comp_apply, Fin.cons_succ, hs, Fin.append_right]

private lemma coprod_one_ιMulti_aux : ∀ (n : ℕ) (v : Fin (n + 1) → V),
    coprod R V 1 n (ιMulti R (1 + n) (v ∘ Fin.cast (Nat.add_comm 1 n))) = ∑ l : Fin (n + 1),
      (-1 : R) ^ (l : ℕ) • (ιMulti R 1 ![v l] ⊗ₜ[R] ιMulti R n (v ∘ l.succAbove))
  | 0, v => by
    rw [coprod_def, alternatingMapLinearEquiv_apply_ιMulti, Fin.sum_univ_one, Fin.val_zero,
      AlternatingMap.pairedWedge_zero_deg_right_apply, pow_zero, one_smul]
    exact congrArg₂ (· ⊗ₜ[R] ·) (congrArg (ιMulti R 1) (by ext i; fin_cases i; rfl))
      (congrArg (ιMulti R 0) (by ext i; exact Fin.elim0 i))
  | n + 1, v => by
    let u : Fin (1 + n) → V := (v ∘ Fin.succ) ∘ Fin.cast (Nat.add_comm 1 n)
    let id1 := LinearMap.id (R := R) (M := ⋀[R]^1 V)
    let f := (extEq (R := R) (V := V) (Nat.add_comm 1 n)).toLinearMap ∘ₗ
      wedge R V 1 n (ιMulti R 1 ![v 0])
    have hw : v ∘ Fin.cast (Nat.add_comm 1 (n + 1)) = Matrix.vecCons (v 0) u := by
      ext k; cases k using Fin.cases <;> [rfl; exact congrArg v (Fin.ext (by dsimp [u]))]
    have hcur : (ιMulti R (n + 1)).curryLeft (v 0) = f.compAlternatingMap (ιMulti R n) := by
      ext y; simp only [AlternatingMap.curryLeft_apply_apply,
        LinearMap.compAlternatingMap_apply, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
        wedge_ιMulti, ofEq_ιMulti (Nat.add_comm 1 n), cons_append_one_eq]; congr 1
    have hcomp := DFunLike.congr_fun (AlternatingMap.compAlternatingMap_pairedWedge
      (N₃ := ⋀[R]^1 V ⊗[R] ⋀[R]^n V) (G₃ := ⋀[R]^1 V ⊗[R] ⋀[R]^(n + 1) V)
      (TensorProduct.mk R _ _) (TensorProduct.mk R _ _) id1 f (TensorProduct.map id1 f)
      (fun _ _ ↦ rfl) (ιMulti R 1) (ιMulti R n)) u
    rw [show id1.compAlternatingMap (ιMulti R 1) = ιMulti R 1 from by ext; rfl] at hcomp
    have ih := coprod_one_ιMulti_aux n (v ∘ Fin.succ)
    rw [coprod_def, alternatingMapLinearEquiv_apply_ιMulti] at ih ⊢
    rw [hw, ← AlternatingMap.curryLeft_apply_apply, AlternatingMap.curryLeft_pairedWedge
      (N₃ := ⋀[R]^1 V ⊗[R] ⋀[R]^(n + 1) V) (TensorProduct.mk R _ _) (ιMulti R 1)
      (ιMulti R (n + 1)) (v 0), add_apply, smul_apply, AlternatingMap.domDomCongr_apply,
      AlternatingMap.pairedWedge_zero_deg_left_apply (N₃ := ⋀[R]^1 V ⊗[R] ⋀[R]^(n + 1) V),
      hcur, ← hcomp, LinearMap.compAlternatingMap_apply, ih, map_sum,
      show (-1 : ℤ) ^ (0 + 1) = (-1 : ℤ) from rfl, neg_one_zsmul, ← neg_one_smul R,
      Finset.smul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, one_smul]
    rw [show TensorProduct.mk R (⋀[R]^1 V) (⋀[R]^(n + 1) V) ((ιMulti R 1).curryLeft (v 0) 0)
        (ιMulti R (n + 1) ((u ∘ finCongr (by omega)) ∘ Fin.natAdd 0)) = ιMulti R 1 ![v 0] ⊗ₜ[R]
        ιMulti R (n + 1) (v ∘ (0 : Fin (n + 2)).succAbove) from congrArg₂ (· ⊗ₜ[R] ·)
      (by rw [AlternatingMap.curryLeft_apply_apply]; congr 1; ext i; fin_cases i; rfl)
      (congrArg (ιMulti R (n + 1)) (by ext i; exact congrArg v (Fin.ext (by dsimp [u]; simp))))]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, TensorProduct.map_tmul, LinearMap.id_apply, smul_smul, ← pow_succ']
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, wedge_ιMulti,
      ofEq_ιMulti (Nat.add_comm 1 n), cons_append_one_eq]
    congr 3; ext i; cases i using Fin.cases <;> simp

private lemma coprod_one_ιMulti (n : ℕ) (v : Fin (n + 1) → V) : coprod R V 1 n
    (extEq (Nat.add_comm n 1) (ιMulti R (n + 1) v)) = ∑ l : Fin (n + 1), (-1 : R) ^ (l : ℕ) •
      (ιMulti R 1 ![v l] ⊗ₜ[R] ιMulti R n (v ∘ l.succAbove)) := by
  rw [ofEq_ιMulti (Nat.add_comm n 1) v]; exact coprod_one_ιMulti_aux n v
end

/-- **Basis evaluation formula** (`\eqref{BianchiBasis}`) for `bianchiOp` on a pure wedge. -/
theorem bianchiOp_ιMulti_tmul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p q : ℕ) (u : Fin p → V) (v : Fin (q + 1) → V) :
    bianchiOp p q (ιMulti R p u ⊗ₜ[R] ιMulti R (q + 1) v) =
      ∑ l : Fin (q + 1), (-1 : R) ^ ((l : ℕ) + 1) •
        (LinearEquiv.ofEq (⋀[R]^(1 + p) V) (⋀[R]^(p + 1) V)
            (congrArg (fun k ↦ ⋀[R]^k V) (Nat.add_comm 1 p))
            (exteriorPower.wedge R V 1 p (ιMulti R 1 ![v l]) (ιMulti R p u)) ⊗ₜ[R]
          ιMulti R q (v ∘ l.succAbove)) := by
  rw [bianchiOp_def, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.lTensor_tmul, LinearMap.comp_apply]
  change (-1 : R) • (LinearMap.rTensor (⋀[R]^q V) _ ((TensorProduct.assoc R _ _ _).symm.toLinearMap
    (ιMulti R p u ⊗ₜ[R] coprod R V 1 q (extEq (Nat.add_comm q 1) (ιMulti R (q + 1) v))))) = _
  rw [coprod_one_ιMulti, TensorProduct.tmul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [TensorProduct.tmul_smul, map_smul, map_smul,
    LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearEquiv.coe_coe,
    smul_smul, pow_succ']

/-- Basis evaluation formula for `bianchiOp` written directly with `Fin.cons (v l) u`. -/
@[simp]
theorem bianchiOp_ιMulti_tmul_cons {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p q : ℕ) (u : Fin p → V) (v : Fin (q + 1) → V) :
    bianchiOp p q (ιMulti R p u ⊗ₜ[R] ιMulti R (q + 1) v) =
      ∑ l : Fin (q + 1), (-1 : R) ^ ((l : ℕ) + 1) •
        (ιMulti R (p + 1) (Fin.cons (v l) u) ⊗ₜ[R] ιMulti R q (v ∘ l.succAbove)) := by
  rw [bianchiOp_ιMulti_tmul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [wedge_ιMulti, ofEq_ιMulti (Nat.add_comm 1 p), cons_append_one_eq]

private lemma pairingDual_ofEq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : ℕ} (h : a = b) (x : ⋀[R]^a (Dual R M)) (v : Fin b → M) :
    pairingDual R M b (extEq h x) (ιMulti R b v) =
      pairingDual R M a x (ιMulti R a (v ∘ Fin.cast h)) := by subst h; rfl

/-- Compatibility of `bianchiOp` with `bianchiSum` (`\eqref{Bianchi}`) on `Module.Dual ℝ V`. -/
theorem tensorEval_bianchiOp {V : Type*} [AddCommGroup V] [Module ℝ V] {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    tensorEval (bianchiOp p q T) i j = bianchiSum T i j := by
  induction T using doubleForm_ind with
  | zero => simp | add _ _ h₁ h₂ => simp only [map_add, tensorEval_add, bianchiSum_add, h₁, h₂]
  | smul c _ h => simp only [map_smul, tensorEval_smul, bianchiSum_smul, h]
  | pure f g =>
    rw [bianchiOp_ιMulti_tmul, tensorEval_sum, bianchiSum_def]; simp_rw [tensorEval_smul,
      tensorEval_tmul, pairingDual_ofEq (Nat.add_comm 1 p),
      pairingDual_wedge_eq_pairingDualTensor_coprod, ← ofEq_ιMulti (Nat.add_comm p 1) i,
      coprod_one_ιMulti, map_sum, Finset.sum_mul, Finset.mul_sum, map_smul,
      pairingDualTensor_tmul_tmul, smul_eq_mul, pairingDual_ιMulti_ιMulti, Matrix.det_unique,
      Matrix.of_apply, Function.comp_apply, mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Matrix.det_succ_row _ 0]; simp only
      [Matrix.of_apply, Fin.val_zero, zero_add, pow_succ', mul_assoc, Finset.mul_sum,
      Fin.cons_zero, Fin.default_eq_zero, Matrix.cons_val_zero]; symm
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [show (Matrix.of fun a c : Fin (q + 1) ↦ g c
      ((Fin.cons (i m) j : Fin (q + 1) → V) a)).submatrix (Fin.succAbove 0) l.succAbove =
      Matrix.of fun a c : Fin q ↦ g (l.succAbove c) (j a) from by ext a c; simp]; ring

/-- On finite-dimensional `V`, `bianchiOp p q T = 0` iff `bianchiSum T i j = 0` for all `i, j`. -/
theorem bianchiOp_eq_zero_iff_bianchiSum_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1)) :
    bianchiOp p q T = 0 ↔ ∀ (i : Fin (p + 1) → V) (j : Fin q → V), bianchiSum T i j = 0 := by
  refine ⟨fun h i j ↦ by rw [← tensorEval_bianchiOp T i j, h, tensorEval_zero], fun h ↦ ?_⟩
  let b := finBasis ℝ V; let f {r : ℕ} (u : Set.powersetCard (Fin (Module.finrank ℝ V)) r) :
    Fin r → V := b ∘ Set.powersetCard.ofFinEmbEquiv.symm u
  let B := (b.dualBasis.exteriorPower (p + 1)).tensorProduct (b.dualBasis.exteriorPower q)
  apply B.repr.injective; ext ⟨s, t⟩; rw [B.repr.map_zero, Finsupp.zero_apply]
  have hpair {r : ℕ} (u₁ u₂ : Set.powersetCard (Fin (Module.finrank ℝ V)) r) :
      pairingDual ℝ V r (b.dualBasis.exteriorPower r u₁) (ιMulti ℝ r (f u₂)) =
        if u₂ = u₁ then 1 else 0 := by rw [pairingDual_apply_dualBasis_exteriorPower,
    ← ιMulti_family, ← basis_apply, Basis.dualBasis_apply_self]
  have hz := h (f s) (f t); rw [← tensorEval_bianchiOp, ← B.sum_repr (bianchiOp p q T),
    tensorEval_sum] at hz; have hterm (x : _ × _) : tensorEval (B.repr (bianchiOp p q T) x • B x)
      (f s) (f t) = if x = (s, t) then B.repr (bianchiOp p q T) (s, t) else 0 := by
    rcases x with ⟨u, w⟩; rw [Basis.tensorProduct_apply, tensorEval_smul, tensorEval_tmul,
      hpair u s, hpair w t]; split_ifs <;> simp_all
  simpa [hterm] using hz

end BianchiOperator

/-! ### Graded Derivation Rule for `BiForm.wedge` -/

section GradedDerivation

section
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private lemma coe_ofEq {a b : ℕ} (h : a = b) (x : ⋀[R]^a V) :
    ((LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· V) h) x : ⋀[R]^b V) : ExteriorAlgebra R V) = x := by
  subst h; rfl
private lemma coe_mul_anticomm {k l : ℕ} (x : ⋀[R]^k V) (y : ⋀[R]^l V) :
    (x : ExteriorAlgebra R V) * y = (-1 : R) ^ (k * l) • ((y : ExteriorAlgebra R V) * x) := by
  let L₁ := LinearMap.mk₂ R (fun (a : ⋀[R]^k V) (b : ⋀[R]^l V) ↦ (a : ExteriorAlgebra R V) * b)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp)
  let L₂ := LinearMap.mk₂ R (fun (a : ⋀[R]^k V) (b : ⋀[R]^l V) ↦ (-1 : R) ^ (k * l) •
      ((b : ExteriorAlgebra R V) * a)) (fun _ _ _ ↦ by simp [mul_add, smul_add])
    (fun c _ _ ↦ by simp [smul_comm c]) (fun _ _ _ ↦ by simp [add_mul, smul_add])
    (fun c _ _ ↦ by simp [smul_comm c])
  exact LinearMap.congr_fun₂ (LinearMap.ext_on (ιMulti_span R k V) (f := L₁) (g := L₂) fun _
    ⟨_, hu⟩ ↦ LinearMap.ext_on (ιMulti_span R l V) (f := L₁ _) (g := L₂ _) fun _ ⟨_, hv⟩ ↦ by
    subst hu hv; dsimp [L₁, L₂]; rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, Units.smul_def,
      ← Int.cast_smul_eq_zsmul R, mul_comm k l]; simp) x y
private lemma doubleForm_ind₂ {p₁ q₁ p₂ q₂ : ℕ} {P : DF R V p₁ q₁ → DF R V p₂ q₂ → Prop}
    (z₁ : ∀ T₂, P 0 T₂) (a₁ : ∀ x y T₂, P x T₂ → P y T₂ → P (x + y) T₂)
    (s₁ : ∀ (c : R) x T₂, P x T₂ → P (c • x) T₂) (z₂ : ∀ T₁, P T₁ 0)
    (a₂ : ∀ T₁ x y, P T₁ x → P T₁ y → P T₁ (x + y)) (s₂ : ∀ T₁ (c : R) x, P T₁ x → P T₁ (c • x))
    (pure : ∀ u₁ v₁ u₂ v₂, P (ιMulti R p₁ u₁ ⊗ₜ[R] ιMulti R q₁ v₁)
      (ιMulti R p₂ u₂ ⊗ₜ[R] ιMulti R q₂ v₂)) (T₁ : DF R V p₁ q₁) (T₂ : DF R V p₂ q₂) :
    P T₁ T₂ := by
  induction T₁ using doubleForm_ind with
  | zero => exact z₁ T₂ | add _ _ h₁ h₂ => exact a₁ _ _ T₂ h₁ h₂
  | smul _ _ h => exact s₁ _ _ T₂ h
  | pure u₁ v₁ =>
    induction T₂ using doubleForm_ind with
    | zero => exact z₂ _ | add _ _ h₁ h₂ => exact a₂ _ _ _ h₁ h₂
    | smul _ _ h => exact s₂ _ _ _ h | pure u₂ v₂ => exact pure u₁ v₁ u₂ v₂
private lemma cons_append_eq {α : Type*} (x : α) {p₁ p₂ : ℕ} (u₁ : Fin p₁ → α) (u₂ : Fin p₂ → α) :
    Fin.cons x (Fin.append u₁ u₂) = Fin.append (Fin.cons x u₁) u₂ ∘
      Fin.cast (by omega : p₁ + p₂ + 1 = p₁ + 1 + p₂) := by
  ext k; cases k using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.addCases with
    | left r =>
      simp only [Function.comp_apply, Fin.cons_succ, Fin.append_left]
      have hcast : Fin.cast (by omega : p₁ + p₂ + 1 = p₁ + 1 + p₂) (Fin.castAdd p₂ r).succ =
          Fin.castAdd p₂ r.succ := Fin.ext rfl
      rw [hcast, Fin.append_left]; rfl
    | right m =>
      simp only [Function.comp_apply, Fin.cons_succ, Fin.append_right]
      have hcast : Fin.cast (by omega : p₁ + p₂ + 1 = p₁ + 1 + p₂) (Fin.natAdd p₁ m).succ =
          Fin.natAdd (p₁ + 1) m := Fin.ext (by dsimp; omega)
      rw [hcast, Fin.append_right]
private lemma append_comp_succAbove_inl {α : Type*} {q₁ q₂ : ℕ} (v₁ : Fin (q₁ + 1) → α)
    (v₂ : Fin q₂ → α) (hq : (q₁ + 1) + q₂ = q₁ + q₂ + 1) (a : Fin (q₁ + 1)) :
    (Fin.append v₁ v₂ ∘ Fin.cast hq.symm) ∘ (Fin.cast hq (Fin.castAdd q₂ a)).succAbove =
      Fin.append (v₁ ∘ a.succAbove) v₂ := by
  ext k; cases k using Fin.addCases with
  | left r =>
    simp only [Function.comp_apply, Fin.append_left]; rw [← Fin.append_left v₁ v₂]
    exact congrArg (Fin.append v₁ v₂) (Fin.ext (by simp [Fin.val_succAbove]))
  | right m =>
    have := a.isLt; simp only [Function.comp_apply, Fin.append_right]
    rw [← Fin.append_right v₁ v₂]
    exact congrArg (Fin.append v₁ v₂) (Fin.ext (by simp [Fin.val_succAbove]; split_ifs <;> omega))
private lemma append_comp_succAbove_inr {α : Type*} {q₁ q₂ n : ℕ} (v₁ : Fin q₁ → α)
    (v₂ : Fin (q₂ + 1) → α) (hq : q₁ + (q₂ + 1) = n + 1) (hn : n = q₁ + q₂) (b : Fin (q₂ + 1)) :
    (Fin.append v₁ v₂ ∘ Fin.cast hq.symm) ∘ (Fin.cast hq (Fin.natAdd q₁ b)).succAbove =
      Fin.append v₁ (v₂ ∘ b.succAbove) ∘ Fin.cast hn := by
  ext k; rw [show k = Fin.cast hn.symm (Fin.cast hn k) from Fin.ext rfl]
  cases Fin.cast hn k using Fin.addCases with
  | left r =>
    have := r.isLt; simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Fin.append_left]; rw [← Fin.append_left v₁ v₂]
    exact congrArg (Fin.append v₁ v₂) (Fin.ext (by simp [Fin.val_succAbove]; omega))
  | right m =>
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.append_right]
    rw [← Fin.append_right v₁ v₂]
    exact congrArg (Fin.append v₁ v₂) (Fin.ext (by simp [Fin.val_succAbove]; split_ifs <;> omega))
private lemma ιMulti_cons_append_comm {p₁ p₂ : ℕ} (x : V) (u₁ : Fin p₁ → V) (u₂ : Fin p₂ → V) :
    ιMulti R (p₁ + p₂ + 1) (Fin.cons x (Fin.append u₁ u₂)) = (-1 : R) ^ p₁ •
      ιMulti R (p₁ + p₂ + 1) (Fin.append u₁ (Fin.cons x u₂) ∘ Fin.cast (by omega)) := by
  apply Subtype.ext; have hc {n : ℕ} (y : V) (w : Fin n → V) : (ιMulti R (n + 1) (Fin.cons y w) :
      ExteriorAlgebra R V) = ExteriorAlgebra.ι R y * (ιMulti R n w : ExteriorAlgebra R V) := by
    simp [ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]; rfl
  have hant := coe_mul_anticomm (ιMulti R 1 ![x]) (ιMulti R p₁ u₁)
  rw [show (ιMulti R 1 ![x] : ExteriorAlgebra R V) = ExteriorAlgebra.ι R x from by
    simp [ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply], one_mul] at hant
  rw [hc x (Fin.append u₁ u₂), SetLike.val_smul, ← ofEq_ιMulti (by omega : p₁ + (p₂ + 1) = p₁ +
    p₂ + 1), coe_ofEq (by omega : p₁ + (p₂ + 1) = p₁ + p₂ + 1), ← wedge_ιMulti, ← wedge_ιMulti,
    coe_wedge, coe_wedge, hc x u₂, ← mul_assoc, hant, smul_mul_assoc, mul_assoc]
end

private lemma ofEq_sum {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂) {ι : Type*} (t : Finset ι)
    (f : ι → DF R V r₁ s₁) :
    BiForm.ofEq hr hs (∑ i ∈ t, f i) = ∑ i ∈ t, BiForm.ofEq hr hs (f i) := by
  subst hr hs; simp
private lemma wedge_sum_left {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p₁ q₁ p₂ q₂ : ℕ} {ι : Type*} (t : Finset ι) (f : ι → DF R V p₁ q₁) (T₂ : DF R V p₂ q₂) :
    BiForm.wedge R V V p₁ q₁ p₂ q₂ (∑ i ∈ t, f i) T₂ =
      ∑ i ∈ t, BiForm.wedge R V V p₁ q₁ p₂ q₂ (f i) T₂ := by
  rw [map_sum (BiForm.wedge R V V p₁ q₁ p₂ q₂), LinearMap.sum_apply]
private lemma wedge_sum_right {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p₁ q₁ p₂ q₂ : ℕ} {ι : Type*} (t : Finset ι) (T₁ : DF R V p₁ q₁) (f : ι → DF R V p₂ q₂) :
    BiForm.wedge R V V p₁ q₁ p₂ q₂ T₁ (∑ i ∈ t, f i) =
      ∑ i ∈ t, BiForm.wedge R V V p₁ q₁ p₂ q₂ T₁ (f i) :=
  map_sum (BiForm.wedge R V V p₁ q₁ p₂ q₂ T₁) f t

/-- **Graded derivation rule** for `bianchiOp` with respect to `BiForm.wedge`. -/
theorem bianchiOp_wedge {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p₁ q₁ p₂ q₂ : ℕ} (T₁ : DifferentialGeometry.DoubleForm R V p₁ (q₁ + 1))
    (T₂ : DifferentialGeometry.DoubleForm R V p₂ (q₂ + 1)) :
    bianchiOp (p₁ + p₂) (q₁ + q₂ + 1) (BiForm.ofEq rfl (by omega)
        (BiForm.wedge R V V p₁ (q₁ + 1) p₂ (q₂ + 1) T₁ T₂)) =
      BiForm.ofEq (by omega) (by omega)
          (BiForm.wedge R V V (p₁ + 1) q₁ p₂ (q₂ + 1) (bianchiOp p₁ q₁ T₁) T₂) +
        (-1 : R) ^ (p₁ + q₁ + 1) • BiForm.ofEq (by omega) (by omega)
          (BiForm.wedge R V V p₁ (q₁ + 1) (p₂ + 1) q₂ T₁ (bianchiOp p₂ q₂ T₂)) := by
  induction T₁, T₂ using doubleForm_ind₂ with
  | z₁ | z₂ => simp only [LinearEquiv.map_zero, LinearMap.map_zero, LinearMap.zero_apply,
      smul_zero, add_zero]
  | a₁ _ _ _ h₁ h₂ | a₂ _ _ _ h₁ h₂ => simp only [LinearEquiv.map_add, LinearMap.add_apply,
      LinearMap.map_add, h₁, h₂, smul_add]; abel
  | s₁ _ _ _ h | s₂ _ _ _ h =>
    simp only [LinearEquiv.map_smul, LinearMap.smul_apply, LinearMap.map_smul, h, smul_add]
    rw [smul_comm _ ((-1 : R) ^ _)]
  | pure u₁ v₁ u₂ v₂ =>
    have hq : (q₁ + 1) + (q₂ + 1) = (q₁ + q₂ + 1) + 1 := by omega
    rw [BiForm.wedge_tmul, wedge_ιMulti (k := p₁), wedge_ιMulti (k := q₁ + 1),
      BiForm.ofEq_ιMulti_tmul, bianchiOp_ιMulti_tmul_cons, bianchiOp_ιMulti_tmul_cons,
      bianchiOp_ιMulti_tmul_cons, wedge_sum_left, ofEq_sum, wedge_sum_right, ofEq_sum,
      Finset.smul_sum]
    simp only [LinearMap.map_smul, LinearMap.smul_apply, LinearEquiv.map_smul,
      BiForm.wedge_tmul, wedge_ιMulti, BiForm.ofEq_ιMulti_tmul, Fin.cast_refl, Function.comp_id]
    rw [← (finCongr hq).sum_comp, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [show finCongr hq (finSumFinEquiv (.inl a)) =
        Fin.cast hq (Fin.castAdd (q₂ + 1) a) from Fin.ext (by simp), show (Fin.cast hq
        (Fin.castAdd (q₂ + 1) a) : ℕ) = a from rfl, show (Fin.append v₁ v₂ ∘ Fin.cast hq.symm)
        (Fin.cast hq (Fin.castAdd (q₂ + 1) a)) = v₁ a from by simp [Fin.append_left],
        cons_append_eq (v₁ a) u₁ u₂, append_comp_succAbove_inl v₁ v₂ hq a]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [show finCongr hq (finSumFinEquiv (.inr b)) =
        Fin.cast hq (Fin.natAdd (q₁ + 1) b) from Fin.ext (by simp), show (Fin.cast hq
        (Fin.natAdd (q₁ + 1) b) : ℕ) = q₁ + 1 + b from rfl, show (Fin.append v₁ v₂ ∘
        Fin.cast hq.symm) (Fin.cast hq (Fin.natAdd (q₁ + 1) b)) = v₂ b from by
        simp [Fin.append_right], ιMulti_cons_append_comm (R := R) (v₂ b) u₁ u₂,
        append_comp_succAbove_inr v₁ v₂ hq (by omega : q₁ + q₂ + 1 = (q₁ + 1) + q₂) b,
        TensorProduct.smul_tmul', smul_smul, smul_smul, ← pow_add, ← pow_add,
        show q₁ + 1 + (b : ℕ) + 1 + p₁ = p₁ + q₁ + 1 + ((b : ℕ) + 1) by omega]; rfl

/-- Graded derivation rule when the left factor has second degree `0`. -/
theorem bianchiOp_wedge_zero_left {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p₁ p₂ q₂ : ℕ} (T₁ : DifferentialGeometry.DoubleForm R V p₁ 0)
    (T₂ : DifferentialGeometry.DoubleForm R V p₂ (q₂ + 1)) :
    bianchiOp (p₁ + p₂) q₂ (BiForm.ofEq rfl (Nat.zero_add (q₂ + 1))
        (BiForm.wedge R V V p₁ 0 p₂ (q₂ + 1) T₁ T₂)) =
      (-1 : R) ^ p₁ • BiForm.ofEq (by omega) (Nat.zero_add q₂)
        (BiForm.wedge R V V p₁ 0 (p₂ + 1) q₂ T₁ (bianchiOp p₂ q₂ T₂)) := by
  induction T₁, T₂ using doubleForm_ind₂ with
  | z₁ | z₂ => simp only [LinearEquiv.map_zero, LinearMap.map_zero, LinearMap.zero_apply,
      smul_zero]
  | a₁ _ _ _ h₁ h₂ | a₂ _ _ _ h₁ h₂ => simp only [LinearEquiv.map_add, LinearMap.map_add,
      LinearMap.add_apply, h₁, h₂, smul_add]
  | s₁ _ _ _ h | s₂ _ _ _ h =>
    simp only [LinearEquiv.map_smul, LinearMap.map_smul, LinearMap.smul_apply, h]
    rw [smul_comm _ ((-1 : R) ^ _)]
  | pure u₁ v₁ u₂ v₂ =>
    have hz {m : ℕ} (w : Fin m → V) : Fin.append v₁ w ∘ Fin.cast (Nat.zero_add m).symm = w := by
      ext k; simp [Fin.append, Fin.addCases]
    rw [BiForm.wedge_tmul, wedge_ιMulti (k := p₁), wedge_ιMulti (k := 0), BiForm.ofEq_ιMulti_tmul,
      bianchiOp_ιMulti_tmul_cons, bianchiOp_ιMulti_tmul_cons, wedge_sum_right, ofEq_sum,
      Finset.smul_sum]
    simp only [LinearMap.map_smul, LinearEquiv.map_smul, BiForm.wedge_tmul, wedge_ιMulti,
      BiForm.ofEq_ιMulti_tmul, Fin.cast_refl, Function.comp_id]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hz, hz, ιMulti_cons_append_comm (R := R) (v₂ b) u₁ u₂, TensorProduct.smul_tmul',
      smul_smul, smul_smul, mul_comm ((-1 : R) ^ p₁)]; rfl

/-- Graded derivation rule when the right factor has second degree `0`. -/
theorem bianchiOp_wedge_zero_right {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p₁ q₁ p₂ : ℕ} (T₁ : DifferentialGeometry.DoubleForm R V p₁ (q₁ + 1))
    (T₂ : DifferentialGeometry.DoubleForm R V p₂ 0) :
    bianchiOp (p₁ + p₂) q₁ (BiForm.ofEq rfl (Nat.add_zero (q₁ + 1))
        (BiForm.wedge R V V p₁ (q₁ + 1) p₂ 0 T₁ T₂)) =
      BiForm.ofEq (by omega) (Nat.add_zero q₁)
        (BiForm.wedge R V V (p₁ + 1) q₁ p₂ 0 (bianchiOp p₁ q₁ T₁) T₂) := by
  induction T₁, T₂ using doubleForm_ind₂ with
  | z₁ | z₂ => simp only [LinearEquiv.map_zero, LinearMap.map_zero, LinearMap.zero_apply]
  | a₁ _ _ _ h₁ h₂ | a₂ _ _ _ h₁ h₂ => simp only [LinearEquiv.map_add, LinearMap.map_add,
      LinearMap.add_apply, h₁, h₂]
  | s₁ _ _ _ h | s₂ _ _ _ h => simp only [LinearEquiv.map_smul, LinearMap.map_smul,
      LinearMap.smul_apply, h]
  | pure u₁ v₁ u₂ v₂ =>
    have hz {m : ℕ} (w : Fin m → V) : Fin.append w v₂ = w := by ext k; exact Fin.append_left ..
    rw [BiForm.wedge_tmul, wedge_ιMulti (k := p₁), wedge_ιMulti (k := q₁ + 1),
      BiForm.ofEq_ιMulti_tmul, bianchiOp_ιMulti_tmul_cons, bianchiOp_ιMulti_tmul_cons,
      wedge_sum_left, ofEq_sum]
    simp only [LinearMap.map_smul, LinearMap.smul_apply, LinearEquiv.map_smul,
      BiForm.wedge_tmul, wedge_ιMulti, Fin.cast_refl, Function.comp_id]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [BiForm.ofEq_tmul, ofEq_ιMulti (by omega : p₁ + 1 + p₂ = p₁ + p₂ + 1),
      ofEq_ιMulti (Nat.add_zero q₁), hz, hz, cons_append_eq (v₁ a) u₁ u₂]; rfl

/-- If `bianchiOp 2 1 T = 0`, then `bianchiOp (2 * k) (2 * k - 1)` vanishes on `T^k` (`1 ≤ k`). -/
theorem bianchiOp_wedgePow_eq_zero_of_eq_zero {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {T : DifferentialGeometry.DoubleForm R V 2 2}
    (hT : bianchiOp 2 1 T = 0) {k : ℕ} (hk : 1 ≤ k) :
    bianchiOp (2 * k) (2 * k - 1)
        (BiForm.ofEq rfl (by omega : 2 * k = (2 * k - 1) + 1) (BiForm.wedgePow T k)) = 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show BiForm.ofEq rfl (by omega : 2 * 1 = (2 * 1 - 1) + 1) (BiForm.wedgePow T 1) =
      BiForm.ofEq (Nat.mul_one 2) (Nat.mul_one 2) (BiForm.wedgePow T 1) from rfl,
      BiForm.wedgePow_one, hT]
  | succ m hm ih =>
    let P := BiForm.ofEq rfl (by omega : 2 * m = (2 * m - 1) + 1) (BiForm.wedgePow T m)
    obtain ⟨hp, hq⟩ : 2 * m + 2 = 2 * (m + 1) ∧ 2 * m - 1 + 1 + 1 = 2 * (m + 1) - 1 := by omega
    rw [show BiForm.ofEq rfl (by omega : 2 * (m + 1) = (2 * (m + 1) - 1) + 1)
        (BiForm.wedgePow T (m + 1)) = BiForm.ofEq hp (congrArg (· + 1) hq) (BiForm.ofEq rfl
        (by omega) (BiForm.wedge R V V (2 * m) ((2 * m - 1) + 1) 2 2 P T)) from by
        rw [BiForm.wedgePow_succ, show BiForm.wedgePow T m = BiForm.ofEq rfl (by omega) P from by
          simp [P], BiForm.wedge_ofEq_left, BiForm.ofEq_ofEq, BiForm.ofEq_ofEq], bianchiOp_ofEq hp
      hq, bianchiOp_wedge P T, ih, hT]; simp only [LinearMap.map_zero, LinearMap.zero_apply,
      LinearEquiv.map_zero, smul_zero, add_zero]

end GradedDerivation

/-! ### Inner-Product Adjointness and the Bianchi–Star Identity (`\eqref{BianchiStar}`) -/

section BianchiStarIdentity

private lemma inner_eq_pairingDual_map {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (a b : ⋀[ℝ]^k V) :
    ⟪a, b⟫ = pairingDual ℝ V k (exteriorPower.map k (innerₗ V) a) b := by
  let L₂ := (pairingDual ℝ V k).comp (exteriorPower.map k (innerₗ V))
  exact LinearMap.congr_fun₂ (LinearMap.ext_on (ιMulti_span ℝ k V) (f := innerₗ _) (g := L₂)
    fun _ ⟨_, hu⟩ ↦ LinearMap.ext_on (ιMulti_span ℝ k V) (f := innerₗ _ _) (g := L₂ _) fun _
    ⟨_, hv⟩ ↦ by subst hu hv; simp [L₂, inner_ιMulti_ιMulti]) a b

/-- **Metric wedge–coproduct adjointness**: `exteriorPower.wedge ℝ V r s` is adjoint to
`exteriorPower.coprod ℝ V r s`. -/
theorem inner_wedge_eq_inner_coprod {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (r s : ℕ) (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s V) (z : ⋀[ℝ]^(r + s) V) :
    ⟪exteriorPower.wedge ℝ V r s x y, z⟫ = ⟪x ⊗ₜ[ℝ] y, exteriorPower.coprod ℝ V r s z⟫ := by
  rw [inner_eq_pairingDual_map, ← exteriorPower.wedge_map_apply,
    pairingDual_wedge_eq_pairingDualTensor_coprod]
  induction exteriorPower.coprod ℝ V r s z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [TensorProduct.inner_tmul, pairingDualTensor_tmul_tmul, inner_eq_pairingDual_map]
  | add _ _ h₁ h₂ => simp only [inner_add_right, map_add, h₁, h₂]

private lemma neg_one_pow_congr {e₁ e₂ : ℕ} (h : e₁ % 2 = e₂ % 2) : (-1 : ℝ) ^ e₁ = (-1 : ℝ) ^ e₂
    := by rw [← Nat.div_add_mod e₁ 2, ← Nat.div_add_mod e₂ 2, h]; simp [pow_add, pow_mul]
private lemma neg_neg_one_pow_eq {e q : ℕ} (h : e % 2 = q % 2) :
    -((-1 : ℝ) ^ e) = (-1 : ℝ) ^ (1 + q) := by rw [neg_one_pow_congr h, pow_add]; ring
section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
private lemma inner_ofEq_left {k l : ℕ} (h : k = l) (x : ⋀[ℝ]^k V) (y : ⋀[ℝ]^l V) :
    ⟪extEq h x, y⟫ = ⟪x, extEq h.symm y⟫ := by subst h; rfl
private lemma bianchiOp_tmul_inner_eq {p q : ℕ} (u : ⋀[ℝ]^p V) (v : ⋀[ℝ]^(q + 1) V)
    (a : ⋀[ℝ]^1 V) (Y : ⋀[ℝ]^(p + 1) V) (X : ⋀[ℝ]^q V) (hY : ∀ w : ⋀[ℝ]^1 V,
      ⟪extEq (Nat.add_comm 1 p) (wedge ℝ V 1 p w u), Y⟫ = ⟪w, a⟫) :
    ⟪bianchiOp p q (u ⊗ₜ[ℝ] v), Y ⊗ₜ[ℝ] X⟫ = -⟪extEq (Nat.add_comm q 1) v, wedge ℝ V 1 q a X⟫
    := by
  let wL := (extEq (R := ℝ) (V := V) (Nat.add_comm 1 p)).toLinearMap ∘ₗ
    TensorProduct.lift (wedge ℝ V 1 p).flip
  have hstep (d : ⋀[ℝ]^1 V ⊗[ℝ] ⋀[ℝ]^q V) : ⟪LinearMap.rTensor (⋀[ℝ]^q V) wL
      ((TensorProduct.assoc ℝ _ _ _).symm (u ⊗ₜ[ℝ] d)), Y ⊗ₜ[ℝ] X⟫ = ⟪d, a ⊗ₜ[ℝ] X⟫ := by
    induction d using TensorProduct.inductionOn with
    | tmul w _ => simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, wL,
        LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearEquiv.coe_coe,
        TensorProduct.inner_tmul, hY w]
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, inner_add_left, h₁, h₂]
  rw [bianchiOp_def, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.lTensor_tmul, LinearMap.comp_apply, real_inner_smul_left, neg_one_mul]
  change -⟪LinearMap.rTensor (⋀[ℝ]^q V) wL ((TensorProduct.assoc ℝ _ _ _).symm
    (u ⊗ₜ[ℝ] coprod ℝ V 1 q _)), Y ⊗ₜ[ℝ] X⟫ = _
  rw [hstep, real_inner_comm (a ⊗ₜ[ℝ] X), ← inner_wedge_eq_inner_coprod, real_inner_comm]; rfl
private lemma hodgeStar_ofEq {r₁ r₁' r₂ s₁ s₁' s₂ : ℕ} (hr' : r₁ = r₁') (hs' : s₁ = s₁')
    (hr : r₁' + r₂ = finrank ℝ V) (hs : s₁' + s₂ = finrank ℝ V) (T : DF ℝ V r₁ s₁) :
    DoubleForm.hodgeStar hr hs (BiForm.ofEq hr' hs' T) =
      DoubleForm.hodgeStar (hr' ▸ hr) (hs' ▸ hs) T := by subst hr' hs'; simp
private lemma hodgeStar_ofEq_target {r₁ r₂ r₂' s₁ s₂ s₂' : ℕ} (hr' : r₂ = r₂') (hs' : s₂ = s₂')
    (hr : r₁ + r₂ = finrank ℝ V) (hr2 : r₁ + r₂' = finrank ℝ V) (hs : s₁ + s₂ = finrank ℝ V)
    (hs2 : s₁ + s₂' = finrank ℝ V) (T : DF ℝ V r₁ s₁) : BiForm.ofEq hr' hs'
      (DoubleForm.hodgeStar hr hs T) = DoubleForm.hodgeStar hr2 hs2 T := by subst hr' hs'; simp
end

/-- Pointwise evaluation of `bianchiOp p q T` via `BiForm.eval`. -/
theorem bianchiOp_eval {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ V p (q + 1)) (i : Fin (p + 1) → V) (j : Fin q → V) :
    (bianchiOp p q T).eval i j = ∑ l : Fin (p + 1),
      (-1 : ℝ) ^ ((l : ℕ) + 1) * T.eval (i ∘ l.succAbove) (Fin.cons (i l) j) := by
  induction T using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, BiForm.eval_add, h₁, h₂, mul_add, Finset.sum_add_distrib]
  | tmul u v =>
    rw [BiForm.eval_def]; let a : ⋀[ℝ]^1 V := ∑ l : Fin (p + 1), ((-1 : ℝ) ^ (l : ℕ) *
      ⟪u, ιMulti ℝ p (i ∘ l.succAbove)⟫) • ιMulti ℝ 1 ![i l]
    have hY (w : ⋀[ℝ]^1 V) : ⟪extEq (Nat.add_comm 1 p) (wedge ℝ V 1 p w u),
        ιMulti ℝ (p + 1) i⟫ = ⟪w, a⟫ := by
      rw [inner_ofEq_left (Nat.add_comm 1 p), inner_wedge_eq_inner_coprod, coprod_one_ιMulti,
        inner_sum]; simp only [a, inner_sum, real_inner_smul_right, TensorProduct.smul_tmul',
        TensorProduct.inner_tmul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [bianchiOp_tmul_inner_eq u v a (ιMulti ℝ (p + 1) i) (ιMulti ℝ q j) hY]
    simp only [a, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, inner_sum,
      real_inner_smul_right, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [wedge_ιMulti, inner_ofEq_left (Nat.add_comm q 1), ofEq_ιMulti (Nat.add_comm 1 q),
      cons_append_one_eq, BiForm.eval_tmul, pow_succ']; ring

section HodgeStarHelpers
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (Module.finrank ℝ V = m)] (o : Orientation ℝ V (Fin m))
private lemma inner_hodgeStar_comm {r s : ℕ} (hrs : r + s = finrank ℝ V)
    (hsr : s + r = finrank ℝ V) (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s V) : ⟪o.hodgeStar hrs x, y⟫ =
      (-1 : ℝ) ^ (r * s) * ⟪x, o.hodgeStar hsr y⟫ := by
  rw [← o.inner_hodgeStar_hodgeStar hsr _ y, o.hodgeStar_hodgeStar hrs hsr, real_inner_smul_left]
private lemma volumeEquiv_eq_smul_of_coe {r s : ℕ} (hr : r = finrank ℝ V) (hs : s = finrank ℝ V)
    (c : ℝ) (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s V) (h : (x : ExteriorAlgebra ℝ V) = c • (y :
      ExteriorAlgebra ℝ V)) : o.volumeEquiv (extEq hr x) = c * o.volumeEquiv (extEq hs y) := by
  subst hr hs; simp only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply]; exact (congrArg
    o.volumeEquiv (Subtype.ext (h.trans (Submodule.coe_smul c y).symm))).trans (by simp)
private lemma hodgeStar_hodgeStar_ofEq {k k' l : ℕ} (hkl : k + l = finrank ℝ V)
    (hlk' : l + k' = finrank ℝ V) (hk : k = k') (x : ⋀[ℝ]^k V) : o.hodgeStar hlk'
      (o.hodgeStar hkl x) = (-1 : ℝ) ^ (k * l) • extEq hk x := by
  subst hk; exact o.hodgeStar_hodgeStar hkl hlk' x
private lemma ofEq_eq_smul_hodgeStar_hodgeStar {k k' l : ℕ} (hkl : k + l = finrank ℝ V)
    (hlk' : l + k' = finrank ℝ V) (hk : k = k') (x : ⋀[ℝ]^k V) : extEq hk x = (-1 : ℝ) ^ (k * l)
      • o.hodgeStar hlk' (o.hodgeStar hkl x) := by
  rw [hodgeStar_hodgeStar_ofEq o hkl hlk' hk, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
private lemma o_hodgeStar_ofEq {k l l' : ℕ} (hkl : k + l = finrank ℝ V)
    (hkl' : k + l' = finrank ℝ V) (hl : l = l') (x : ⋀[ℝ]^k V) :
    extEq hl (o.hodgeStar hkl x) = o.hodgeStar hkl' x := by subst hl; rfl
private lemma inner_wedge_one_hodgeStar {k k' l : ℕ} (hk : 1 + k = k') (h1kl : 1 + k + l =
    finrank ℝ V) (h1_kl : 1 + (k + l) = finrank ℝ V) (hkl1 : (k + l) + 1 = finrank ℝ V)
    (hlk' : l + k' = finrank ℝ V) (w : ⋀[ℝ]^1 V) (A : ⋀[ℝ]^k V) (B : ⋀[ℝ]^l V) :
    ⟪extEq hk (wedge ℝ V 1 k w A), o.hodgeStar hlk' B⟫ = ⟪w, ((-1 : ℝ) ^ ((1 + k) * l +
      (k + l))) • o.hodgeStar hkl1 (wedge ℝ V k l A B)⟫ := by
  subst hk; simp only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply]; rw [real_inner_comm,
    inner_hodgeStar_comm o hlk' h1kl, real_inner_comm (o.hodgeStar h1kl _),
    o.inner_hodgeStar_apply h1kl, ← o.volumeEquiv_ofEq_wedge h1kl, volumeEquiv_eq_smul_of_coe o
    h1kl h1_kl 1 _ (wedge ℝ V 1 (k + l) w (wedge ℝ V k l A B)) (by simp [mul_assoc]), one_mul,
    o.volumeEquiv_ofEq_wedge h1_kl, ← o.inner_hodgeStar_apply h1_kl, inner_hodgeStar_comm o h1_kl
    hkl1, one_mul, real_inner_smul_right, pow_add]; ring
private lemma inner_hodgeStar_wedge_one {a c : ℕ} (ha1c : a + (1 + c) = finrank ℝ V)
    (h1ac : 1 + (a + c) = finrank ℝ V) (A : ⋀[ℝ]^a V) (Z : ⋀[ℝ]^1 V) (B : ⋀[ℝ]^c V) :
    ⟪o.hodgeStar ha1c A, wedge ℝ V 1 c Z B⟫ = (-1 : ℝ) ^ a * ⟪o.hodgeStar h1ac Z,
      wedge ℝ V a c A B⟫ := by
  have hcoe : ((wedge ℝ V a (1 + c) A (wedge ℝ V 1 c Z B) : ⋀[ℝ]^(a + (1 + c)) V) :
      ExteriorAlgebra ℝ V) = (-1 : ℝ) ^ a • ((wedge ℝ V 1 (a + c) Z (wedge ℝ V a c A B) :
        ⋀[ℝ]^(1 + (a + c)) V) : ExteriorAlgebra ℝ V) := by
    simp only [coe_wedge]
    rw [← mul_assoc, coe_mul_anticomm A Z, mul_one, smul_mul_assoc, mul_assoc]
  rw [o.inner_hodgeStar_apply ha1c, ← o.volumeEquiv_ofEq_wedge ha1c, volumeEquiv_eq_smul_of_coe o
    ha1c h1ac ((-1 : ℝ) ^ a) _ (wedge ℝ V 1 (a + c) Z (wedge ℝ V a c A B)) hcoe,
    o.volumeEquiv_ofEq_wedge h1ac, ← o.inner_hodgeStar_apply h1ac]
end HodgeStarHelpers

/-- **The Bianchi–Star identity** (`\eqref{BianchiStar}`): on any finite-dimensional real inner
product space `V`, `t * b = (-1)^(p + q) b * t` on `(p, q + 1)`-double forms. -/
theorem transpose_hodgeStar_bianchiOp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {p q a b : ℕ}
    (hp : p + (a + 1) = Module.finrank ℝ V) (hq : (q + 1) + b = Module.finrank ℝ V)
    (T : DifferentialGeometry.DoubleForm ℝ V p (q + 1)) :
    DoubleForm.transpose ℝ V a (b + 1)
        (DoubleForm.hodgeStar (by omega : (p + 1) + a = Module.finrank ℝ V)
          (by omega : q + (b + 1) = Module.finrank ℝ V) (bianchiOp p q T)) =
      (-1 : ℝ) ^ (p + q) •
        bianchiOp b a (DoubleForm.hodgeStar hq hp (DoubleForm.transpose ℝ V p (q + 1) T)) := by
  let lhs := (DoubleForm.transpose ℝ V a (b + 1)).toLinearMap ∘ₗ (DoubleForm.hodgeStar
    (by omega : (p + 1) + a = _) (by omega : q + (b + 1) = _)).toLinearMap ∘ₗ bianchiOp p q
  let rhs := (-1 : ℝ) ^ (p + q) • (bianchiOp b a ∘ₗ (DoubleForm.hodgeStar hq hp).toLinearMap ∘ₗ
    (DoubleForm.transpose ℝ V p (q + 1)).toLinearMap)
  suffices h : lhs = rhs from LinearMap.congr_fun h T
  refine TensorProduct.ext' fun u v ↦ TensorProduct.ext_iff_inner_right.mpr fun x y ↦ ?_
  let : Fact (finrank ℝ V = finrank ℝ V) := ⟨rfl⟩
  let o := (stdOrthonormalBasis ℝ V).toBasis.orientation; let n := finrank ℝ V
  obtain ⟨hp1a, hqb1, hap1, hb1q, hpa1, h1pa, hbq1, h1bq, hbq⟩ : (p + 1) + a = n ∧ q + (b + 1) =
      n ∧ a + (p + 1) = n ∧ (b + 1) + q = n ∧ (p + a) + 1 = n ∧ 1 + (p + a) = n ∧ (b + q) + 1 =
      n ∧ 1 + (b + q) = n ∧ b + q = p + a := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hswap_star (S : DF ℝ V (p + 1) q) : ⟪DoubleForm.transpose ℝ V a (b + 1)
      (DoubleForm.hodgeStar hp1a hqb1 S), x ⊗ₜ[ℝ] y⟫ = (-1 : ℝ) ^ ((p + 1) * a + q * (b + 1)) *
        ⟪S, o.hodgeStar hap1 y ⊗ₜ[ℝ] o.hodgeStar hb1q x⟫ := by
    induction S using TensorProduct.inductionOn with
    | tmul _ _ =>
      rw [DoubleForm.hodgeStar_tmul o, DoubleForm.transpose_tmul, TensorProduct.inner_tmul,
        TensorProduct.inner_tmul, inner_hodgeStar_comm o hp1a hap1,
        inner_hodgeStar_comm o hqb1 hb1q, pow_add]; ring
    | add _ _ h₁ h₂ => simp only [LinearEquiv.map_add, inner_add_left, h₁, h₂, mul_add]
  have hrhs_Y (w : ⋀[ℝ]^1 V) : ⟪extEq (Nat.add_comm 1 b) (wedge ℝ V 1 b w (o.hodgeStar hq v)),
      x⟫ = ⟪w, ((-1 : ℝ) ^ (b + q)) • o.hodgeStar hbq1 (wedge ℝ V b q (o.hodgeStar hq v)
      (o.hodgeStar hb1q x))⟫ := by
    conv_lhs => rw [show x = (-1 : ℝ) ^ ((b + 1) * q) • o.hodgeStar hqb1 (o.hodgeStar hb1q x) from
      by rw [o.hodgeStar_hodgeStar hb1q hqb1, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num]
    rw [real_inner_smul_right, inner_wedge_one_hodgeStar o (Nat.add_comm 1 b) (by omega) h1bq
      hbq1 hqb1 w (o.hodgeStar hq v) (o.hodgeStar hb1q x), real_inner_smul_right, ← mul_assoc,
      ← pow_add, neg_one_pow_congr (by ring_nf; omega : ((b + 1) * q + ((1 + b) * q + (b + q))) %
        2 = (b + q) % 2), ← real_inner_smul_right]
  let I : ℝ := ⟪wedge ℝ V p a u y, extEq hbq (wedge ℝ V b q (o.hodgeStar hq v)
    (o.hodgeStar hb1q x))⟫
  have hlhs_val : ⟪lhs (u ⊗ₜ[ℝ] v), x ⊗ₜ[ℝ] y⟫ = (-1 : ℝ) ^ (1 + q) * I := by
    dsimp [lhs]; rw [hswap_star, bianchiOp_tmul_inner_eq u v _ (o.hodgeStar hap1 y) (o.hodgeStar
      hb1q x) (inner_wedge_one_hodgeStar o (Nat.add_comm 1 p) (by omega) h1pa hpa1 hap1 · u y),
      map_smul, LinearMap.smul_apply, real_inner_smul_right, ofEq_eq_smul_hodgeStar_hodgeStar o hq
      (by omega : b + (1 + q) = n) (Nat.add_comm q 1) v, real_inner_smul_left,
      inner_hodgeStar_wedge_one o (by omega) h1bq, hodgeStar_hodgeStar_ofEq o hpa1 h1bq hbq.symm,
      real_inner_smul_left, inner_ofEq_left hbq.symm]
    simp only [mul_neg, ← mul_assoc, ← pow_add, mul_one]
    rw [← neg_mul, neg_neg_one_pow_eq (q := q) (by ring_nf; omega)]
  have hrhs_val : ⟪rhs (u ⊗ₜ[ℝ] v), x ⊗ₜ[ℝ] y⟫ = (-1 : ℝ) ^ (1 + q) * I := by
    dsimp [rhs]; rw [real_inner_smul_left, DoubleForm.transpose_tmul, DoubleForm.hodgeStar_tmul o,
      bianchiOp_tmul_inner_eq (o.hodgeStar hq v) (o.hodgeStar hp u) _ x y hrhs_Y, map_smul,
      LinearMap.smul_apply, real_inner_smul_right, o_hodgeStar_ofEq o hp (by omega)
        (Nat.add_comm a 1) u, inner_hodgeStar_wedge_one o (by omega) h1pa,
      hodgeStar_hodgeStar_ofEq o hbq1 h1pa hbq, neg_one_pow_congr (by omega : (b + q) % 2 =
        (p + a) % 2), mul_one, real_inner_smul_left, real_inner_comm (wedge ℝ V p a u y)]
    simp only [mul_neg, ← mul_assoc, ← pow_add]
    rw [← neg_mul, neg_neg_one_pow_eq (q := q) (by omega)]
  exact hlhs_val.trans hrhs_val.symm

end BianchiStarIdentity

/-! ### Curvature Corollaries and `SymDoubleTwoForm.bianchiSubmodule` Bridge -/

section CurvatureCorollaries

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
private lemma bianchiOp_two_one_eval (T : DF ℝ V 2 2) (a b c d : V) : (bianchiOp 2 1 T).eval
    ![a, b, c] ![d] = -T.eval ![b, c] ![a, d] + T.eval ![a, c] ![b, d] - T.eval ![a, b]
      ![c, d] := by
  have hs : ![a, b, c] ∘ (0 : Fin 3).succAbove = ![b, c] ∧ ![a, b, c] ∘ (1 : Fin 3).succAbove =
      ![a, c] ∧ ![a, b, c] ∘ (2 : Fin 3).succAbove = ![a, b] ∧ Fin.cons (![a, b, c] 0) ![d] =
      ![a, d] ∧ Fin.cons (![a, b, c] 1) ![d] = ![b, d] ∧ Fin.cons (![a, b, c] 2) ![d] = ![c, d] :=
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> rfl)
  rw [bianchiOp_eval, Fin.sum_univ_three, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
    hs.2.2.2.2.2]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_succ]
  norm_num; ring
private lemma hodgeStar_bianchiOp_eq_zero_two (hd : 2 + 2 = finrank ℝ V) {T : DF ℝ V 2 2}
    (ht : DoubleForm.transpose ℝ V 2 2 T = T) (hb : bianchiOp 2 1 T = 0) :
    bianchiOp 2 1 (DoubleForm.hodgeStar hd hd T) = 0 := by
  have hs := transpose_hodgeStar_bianchiOp (V := V) (p := 2) (q := 1) (a := 1) (b := 2) hd hd T
  rw [hb, LinearEquiv.map_zero, LinearEquiv.map_zero, ht] at hs
  exact (smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num))).mp hs.symm
end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Metric-compatible torsion-free connections satisfy
`bianchiOp 2 1 (curvatureBiForm ...) = 0`. -/
theorem curvatureBiForm_bianchiOp_eq_zero_of_torsion_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) :
    bianchiOp 2 1 (curvatureBiForm (ξ := TangentSpace I) cov hcov x) = 0 := by
  refine BiForm.ext_eval fun i j ↦ ?_; rw [show i = ![i 0, i 1, i 2] from by ext k; fin_cases k
    <;> rfl, show j = ![j 0] from by ext k; fin_cases k; rfl, bianchiOp_two_one_eval,
    BiForm.eval_zero]; simp only [curvatureBiForm_eval, Matrix.cons_val_zero, Matrix.cons_val_one]
  let hm := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hcov x
  have hc := cov.riemannCurvatureTensor_cyclic_eq_zero ht x (i 0) (i 1) (i 2) (j 0)
  simp_rw [← cov.riemannCurvatureTensor_apply]; rw [hm (i 1) (i 2), hm (i 0) (i 2), hm (i 0)
    (i 1), cov.riemannCurvatureTensor_antisymm_first x (i 0) (i 2)]; linarith

/-- For the Levi-Civita connection on `TM`, `curvatureBiForm` satisfies the Bianchi identity. -/
theorem curvatureBiForm_bianchiOp_eq_zero (x : M) :
    bianchiOp 2 1 (curvatureBiForm (ξ := TangentSpace I)
      (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x) = 0 :=
  curvatureBiForm_bianchiOp_eq_zero_of_torsion_eq_zero _ _
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x

/-- For every `k ≥ 1`, `curvaturePower` satisfies `bianchiOp (2 * k) (2 * k - 1) (...) = 0`. -/
theorem curvaturePower_bianchiOp_eq_zero {k : ℕ} (hk : 1 ≤ k) (x : M) :
    bianchiOp (2 * k) (2 * k - 1) (BiForm.ofEq rfl (by omega : 2 * k = (2 * k - 1) + 1)
        (curvaturePower (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) k x)) = 0 := by
  rw [curvaturePower_def]
  exact bianchiOp_wedgePow_eq_zero_of_eq_zero (curvatureBiForm_bianchiOp_eq_zero x) hk

/-- **Corollary (`* R^k` satisfies the Bianchi identity)**: in any dimension with
`2 * k + (d + 1) = finrank ℝ (TangentSpace I x)`, `bianchiOp (d + 1) d (* R^k) = 0` (`1 ≤ k`). -/
theorem hodgeStar_curvaturePower_bianchiOp_eq_zero {k d : ℕ} (hk : 1 ≤ k) (x : M)
    (hd : 2 * k + (d + 1) = Module.finrank ℝ (TangentSpace I x)) :
    bianchiOp (d + 1) d (DoubleForm.hodgeStar hd hd
        (curvaturePower (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) k x)) = 0 := by
  have hs := transpose_hodgeStar_bianchiOp (V := TangentSpace I x) (p := 2 * k) (q := 2 * k - 1)
    (a := d) (b := d + 1) hd (by omega) (BiForm.ofEq rfl (by omega : 2 * k = (2 * k - 1) + 1)
      (curvaturePower (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) k x))
  rw [curvaturePower_bianchiOp_eq_zero hk x, LinearEquiv.map_zero, LinearEquiv.map_zero,
    DoubleForm.transpose_def, BiForm.swap_ofEq, ← DoubleForm.transpose_def, hodgeStar_ofEq,
    (DoubleForm.isCurvatureStructure_iff _).mp (curvaturePower_isCurvatureStructure k x)] at hs
  exact (smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num))).mp hs.symm

/-- On an oriented `4k`-manifold (`1 ≤ k`), `* R^k` satisfies
`bianchiOp (2 * k) (2 * k - 1) = 0`. -/
theorem hodgeStar_curvaturePower_bianchiOp_eq_zero_four_mul {k : ℕ} (hk : 1 ≤ k)
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    bianchiOp (2 * k) (2 * k - 1)
        (BiForm.ofEq rfl (by omega : 2 * k = (2 * k - 1) + 1)
          (DoubleForm.hodgeStar (finrank_tangentSpace_four_mul oM x)
            (finrank_tangentSpace_four_mul oM x)
            (curvaturePower (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
              (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) k x))) = 0 := by
  have hdim := finrank_tangentSpace_four_mul oM x; have hd : 2 * k + ((2 * k - 1) + 1) =
    finrank ℝ (TangentSpace I x) := by omega
  have hb := bianchiOp_ofEq (by omega : (2 * k - 1) + 1 = 2 * k) rfl (DoubleForm.hodgeStar hd hd
    (curvaturePower (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) k x))
  rw [hodgeStar_curvaturePower_bianchiOp_eq_zero hk x hd, LinearEquiv.map_zero,
    hodgeStar_ofEq_target (by omega : (2 * k - 1) + 1 = 2 * k) rfl hd hdim hd hd] at hb
  rwa [hodgeStar_ofEq_target rfl (by omega : 2 * k = (2 * k - 1) + 1) hdim hdim hdim hd]

/-- A `(2, 2)`-curvature structure lies in `SymDoubleTwoForm.bianchiSubmodule` iff
`bianchiOp 2 1 T = 0`. -/
theorem equivSymDoubleTwoForm_mem_bianchiSubmodule_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {T : DifferentialGeometry.DoubleForm ℝ V 2 2} (hT : T.IsCurvatureStructure) :
    DoubleForm.equivSymDoubleTwoForm V ⟨T, (DoubleForm.mem_curvatureStructures_iff T).mpr hT⟩ ∈
        SymDoubleTwoForm.bianchiSubmodule ℝ V ↔ bianchiOp 2 1 T = 0 := by
  rw [SymDoubleTwoForm.mem_bianchiSubmodule_iff_four]
  have hbi (a b c d : V) : (bianchiOp 2 1 T).eval ![a, b, c] ![d] =
      -(T.eval ![a, b] ![c, d] + T.eval ![a, c] ![d, b] + T.eval ![a, d] ![b, c]) := by
    rw [bianchiOp_two_one_eval, (DoubleForm.isCurvatureStructure_iff_eval T).mp hT ![b, c]
      ![a, d], show T.eval ![a, c] ![b, d] = -T.eval ![a, c] ![d, b] from by
        rw [BiForm.eval_def, show ![b, d] = ![d, b] ∘ Equiv.swap (0 : Fin 2) 1 from by
          ext k; fin_cases k <;> rfl, (ιMulti ℝ 2).map_perm]
        simp [Units.smul_def, BiForm.eval_def, TensorProduct.tmul_neg]]; ring
  refine ⟨fun h ↦ BiForm.ext_eval fun i j ↦ ?_, fun h a b c d ↦ ?_⟩
  · have h4 := h (i 0) (i 1) (i 2) (j 0); simp only [SymDoubleTwoForm.eval4_def,
      DoubleForm.equivSymDoubleTwoForm_apply, DoubleForm.equivAlternatingDoubleForm_apply] at h4
    rw [show i = ![i 0, i 1, i 2] from by ext k; fin_cases k <;> rfl, show j = ![j 0] from by
      ext k; fin_cases k; rfl, hbi, h4, neg_zero, BiForm.eval_zero]
  · have h4 := congrArg (fun S : DF ℝ V 3 1 ↦ S.eval ![a, b, c] ![d]) h; rw [hbi,
      BiForm.eval_zero] at h4; simp only [SymDoubleTwoForm.eval4_def,
      DoubleForm.equivSymDoubleTwoForm_apply, DoubleForm.equivAlternatingDoubleForm_apply]
    linarith

/-- On a `4`-manifold, the Hodge dual `* R` belongs to
`SymDoubleTwoForm.bianchiSubmodule ℝ (TangentSpace I x)`. -/
theorem hodgeStar_curvatureBiForm_mem_bianchiSubmodule (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 4) :
    let h2 : 2 + 2 = Module.finrank ℝ (TangentSpace I x) := by omega
    let Rstar := DoubleForm.hodgeStar h2 h2 (curvatureBiForm (ξ := TangentSpace I)
      (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x)
    DoubleForm.equivSymDoubleTwoForm (TangentSpace I x)
        ⟨Rstar, (DoubleForm.mem_curvatureStructures_iff Rstar).mpr
          ((curvatureBiForm_isCurvatureStructure (I := I) (M := M) x).hodgeStar h2)⟩ ∈
      SymDoubleTwoForm.bianchiSubmodule ℝ (TangentSpace I x) := by
  intro h2 Rstar; rw [equivSymDoubleTwoForm_mem_bianchiSubmodule_iff
    ((curvatureBiForm_isCurvatureStructure (I := I) (M := M) x).hodgeStar h2)]
  exact hodgeStar_bianchiOp_eq_zero_two h2 ((DoubleForm.isCurvatureStructure_iff _).mp
    (curvatureBiForm_isCurvatureStructure x)) (curvatureBiForm_bianchiOp_eq_zero x)

end CurvatureCorollaries

/-! ### Non-Triviality and Sharpness Witnesses -/

section Witnesses

/-- Non-triviality witness: on `EuclideanSpace ℝ (Fin 4)`, there exists a `(2, 2)`-curvature
structure `T` on which `bianchiOp 2 1 T ≠ 0`. -/
theorem exists_isCurvatureStructure_bianchiOp_ne_zero_euclideanSpace_four :
    ∃ T : DifferentialGeometry.DoubleForm ℝ (EuclideanSpace ℝ (Fin 4)) 2 2,
      T.IsCurvatureStructure ∧ bianchiOp 2 1 T ≠ 0 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ; let base : DF ℝ _ 2 2 :=
    ιMulti ℝ 2 ![e 0, e 1] ⊗ₜ[ℝ] ιMulti ℝ 2 ![e 2, e 3]
  refine ⟨base.symmetrize, base.symmetrize_isCurvatureStructure, fun h ↦ ?_⟩
  have hev := congrArg (fun S : DF ℝ _ 3 1 ↦ S.eval ![e 0, e 1, e 2] ![e 3]) h
  rw [bianchiOp_two_one_eval, BiForm.eval_zero] at hev; simp only [DoubleForm.symmetrize_def,
    DoubleForm.transpose_def, base, BiForm.eval_add, BiForm.eval_swap, BiForm.eval_tmul,
    inner_ιMulti_ιMulti, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, orthonormal_iff_ite.mp e.orthonormal] at hev; norm_num at hev

/-- Non-triviality witness: `bianchiOp 2 1` is nonzero on `EuclideanSpace ℝ (Fin 4)`. -/
theorem bianchiOp_nontrivial_euclideanSpace_four :
    ∃ T : DifferentialGeometry.DoubleForm ℝ (EuclideanSpace ℝ (Fin 4)) 2 2,
      bianchiOp 2 1 T ≠ 0 :=
  let ⟨T, _, h⟩ := exists_isCurvatureStructure_bianchiOp_ne_zero_euclideanSpace_four; ⟨T, h⟩

/-- On the round `4`-sphere `Metric.sphere (0 : E) 1`, `* R` is nonzero while
`bianchiOp 2 1 (* R) = 0`. -/
theorem hodgeStar_curvatureBiForm_sphere_four_ne_zero_and_bianchi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 4 * 1 + 1)] (p : Metric.sphere (0 : E) 1)
    (hdim : 2 + 2 = Module.finrank ℝ (TangentSpace (𝓡 (4 * 1)) p)) :
    let _ := VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin (4 * 1)))
      (TangentSpace (𝓡 (4 * 1))) p
    DoubleForm.hodgeStar hdim hdim (curvatureBiForm (ξ := TangentSpace (𝓡 (4 * 1)))
      (CovariantDerivative.leviCivitaConnection (𝓡 (4 * 1)) (Metric.sphere (0 : E) 1))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (4 * 1))) p) ≠ 0 ∧
      bianchiOp 2 1 (DoubleForm.hodgeStar hdim hdim (curvatureBiForm
        (ξ := TangentSpace (𝓡 (4 * 1)))
        (CovariantDerivative.leviCivitaConnection (𝓡 (4 * 1)) (Metric.sphere (0 : E) 1))
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (4 * 1))) p)) = 0 := by
  let _ := VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin (4 * 1)))
    (TangentSpace (𝓡 (4 * 1))) p
  have hcur : curvatureBiForm (ξ := TangentSpace (𝓡 (4 * 1)))
      (CovariantDerivative.leviCivitaConnection (𝓡 (4 * 1)) (Metric.sphere (0 : E) 1))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (4 * 1))) p ≠ 0 := by
    intro h0; let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 (4 * 1)) p)
    let u : Fin 2 → TangentSpace (𝓡 (4 * 1)) p := ![b ⟨0, by omega⟩, b ⟨1, by omega⟩]
    have hev := congrArg (fun S : DF ℝ _ 2 2 ↦ S.eval u u) h0; rw [BiForm.eval_zero,
      curvatureBiForm_sphere_eval (k := 1) p u u, inner_ιMulti_ιMulti, Matrix.det_fin_two] at hev
    simp only [u, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      orthonormal_iff_ite.mp b.orthonormal] at hev; norm_num [Fin.ext_iff] at hev
  refine ⟨fun h0 ↦ hcur ((DoubleForm.hodgeStar hdim hdim).injective (h0.trans
      (DoubleForm.hodgeStar hdim hdim).map_zero.symm)), hodgeStar_bianchiOp_eq_zero_two hdim
    ((DoubleForm.isCurvatureStructure_iff _).mp (curvatureBiForm_isCurvatureStructure p))
    (curvatureBiForm_bianchiOp_eq_zero p)⟩

/-- Concrete basepoint instantiation of
`hodgeStar_curvatureBiForm_sphere_four_ne_zero_and_bianchi` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`. -/
theorem hodgeStar_curvatureBiForm_euclidean_sphere_four_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 * 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (hdim : 2 + 2 = Module.finrank ℝ (TangentSpace (𝓡 (4 * 1)) p)),
      let _ := VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin (4 * 1)))
        (TangentSpace (𝓡 (4 * 1))) p
      DoubleForm.hodgeStar hdim hdim (curvatureBiForm (ξ := TangentSpace (𝓡 (4 * 1)))
        (CovariantDerivative.leviCivitaConnection (𝓡 (4 * 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (4 * 1))) p) ≠ 0 ∧
        bianchiOp 2 1 (DoubleForm.hodgeStar hdim hdim (curvatureBiForm
          (ξ := TangentSpace (𝓡 (4 * 1)))
          (CovariantDerivative.leviCivitaConnection (𝓡 (4 * 1))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (4 * 1))) p)) = 0 := by
  intro hfact; have p0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hdim : 2 + 2 = finrank ℝ (TangentSpace (𝓡 (4 * 1)) p0) := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  clear_value hfact; have hw := hodgeStar_curvatureBiForm_sphere_four_ne_zero_and_bianchi p0 hdim
  refine ⟨p0, hdim, ?_⟩; dsimp only; exact ⟨by convert hw.1, by convert hw.2⟩

end Witnesses

end Papers.arxiv_2106_13848
