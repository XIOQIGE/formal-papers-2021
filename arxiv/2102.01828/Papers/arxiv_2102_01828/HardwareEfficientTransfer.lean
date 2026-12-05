module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.HardwareEfficientSpectrum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Exact Pauli-Transfer Intertwining for the Hardware-Efficient Ansatz

Constructs the `2^n`-scaled isometry `pauli3ToVT` between `Z`-invariant diagonal Pauli weights
and `V_T^{⊗ n}`, proves exact intertwining between `pauliBlock` / `pauliLayerLT` and `matrixEM` /
`layerTransferLT`, and transfers the Appendix F.1 spectral contraction factor `r < 1` to both
`pauliLayerLT^[L]` and its Euclidean adjoint `pauliLayerAdj^[L]`.

## Main definitions

* `pauli3Class`, `pauli3Rep`, `IsZInvariantAt`, `IsZInvariant`, `pauli3ToVT`: `Z`-orbit quotient
  and `2^n`-scaled isometry into `V_T^{⊗ n}`.
* `pauliBlock`, `pauliLayerAux`, `pauliLayerLT`, `pauliBlockAdj`, `pauliLayerAdjAux`,
  `pauliLayerAdj`, `pauliDot`: diagonal Pauli-transfer HEA operators and inner product.

## Main results

* `pauli3ToVT_dot`, `pauli3ToVT_basis_E1`: `2^n`-scaled isometry and `E₁` basis mapping.
* `pauli3ToVT_pauliBlock`, `pauli3ToVT_pauliLayerLT`: exact intertwining with `EM` and `LT`.
* `pauliLayerLT_adjoint`, `pauliLayerLT_basic`, `pauliLayerLT_isZInvariant`: adjointness,
  `Z`-invariance creation, and basic conservation laws.
* `pauliLayer_iter_orth_contraction`: exponential `r^(L-1)` contraction on `{w | w 0 = 0 ∧ ∑ w = 0}`
  for both `pauliLayerLT^[L]` and `pauliLayerAdj^[L]`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-- Collapse a single-qubit Pauli index (`0=I, 1=X, 2=Y, 3=Z`) to its `Z`-rotation orbit
(`0=I, 1={X,Y}, 2=Z`). -/
@[expose] def pauli3Class : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

/-- `pauli3Class` on `I`. -/
@[simp] theorem pauli3Class_zero : pauli3Class 0 = 0 := rfl
/-- `pauli3Class` on `X`. -/
@[simp] theorem pauli3Class_one : pauli3Class 1 = 1 := rfl
/-- `pauli3Class` on `Y`. -/
@[simp] theorem pauli3Class_two : pauli3Class 2 = 1 := rfl
/-- `pauli3Class` on `Z`. -/
@[simp] theorem pauli3Class_three : pauli3Class 3 = 2 := rfl

/-- Representative Pauli index for each `Z`-rotation orbit (`0 ↦ I, 1 ↦ X, 2 ↦ Z`). -/
@[expose] def pauli3Rep : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3

/-- A diagonal Pauli weight `w` is `Z`-invariant on qubit `q` if `w(p[q↦X]) = w(p[q↦Y])`. -/
def IsZInvariantAt {n : ℕ} (q : Fin n) (w : (Fin n → Fin 4) → ℝ) : Prop :=
  ∀ p : Fin n → Fin 4, w (Function.update p q 1) = w (Function.update p q 2)

/-- Unfolding characterization of `IsZInvariantAt`. -/
theorem isZInvariantAt_iff {n : ℕ} (q : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    IsZInvariantAt q w ↔ ∀ p : Fin n → Fin 4,
      w (Function.update p q 1) = w (Function.update p q 2) :=
  Iff.rfl

/-- A diagonal Pauli weight `w` is `Z`-invariant if it depends only on `pauli3Class ∘ p`. -/
def IsZInvariant {n : ℕ} (w : (Fin n → Fin 4) → ℝ) : Prop :=
  ∀ p q : Fin n → Fin 4, (∀ i, pauli3Class (p i) = pauli3Class (q i)) → w p = w q

/-- Unfolding characterization of `IsZInvariant`. -/
theorem isZInvariant_iff {n : ℕ} (w : (Fin n → Fin 4) → ℝ) :
    IsZInvariant w ↔
      ∀ p q : Fin n → Fin 4, (∀ i, pauli3Class (p i) = pauli3Class (q i)) → w p = w q :=
  Iff.rfl

/-- Pointwise `IsZInvariantAt` on all qubits is equivalent to `IsZInvariant`. -/
theorem isZInvariant_of_forall_at {n : ℕ} {w : (Fin n → Fin 4) → ℝ}
    (h : ∀ q : Fin n, IsZInvariantAt q w) : IsZInvariant w := by
  intro p q hpq
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      w (fun i => if i.1 < k then q i else p i) = w p := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      let j : Fin n := ⟨k, by omega⟩
      have hdiff : (fun i : Fin n => if i.1 < k + 1 then q i else p i) =
          Function.update (fun i : Fin n => if i.1 < k then q i else p i) j (q j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [j]
        · have hne : i.1 ≠ k := fun hc => hij (Fin.ext hc)
          have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
          simp [hij, hiff]
      have hpj : (fun i : Fin n => if i.1 < k then q i else p i) =
          Function.update (fun i : Fin n => if i.1 < k then q i else p i) j (p j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [j]
        · simp [hij]
      have heq_j : w (Function.update (fun i : Fin n => if i.1 < k then q i else p i) j (q j)) =
          w (Function.update (fun i : Fin n => if i.1 < k then q i else p i) j (p j)) := by
        have hc := hpq j
        generalize p j = a, q j = b at hc ⊢
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd hc (by decide)
          | rfl
          | exact (h j _).symm
          | exact h j _
      rw [hdiff, heq_j, ← hpj, ih (by omega)]
  have hn := hstep n le_rfl
  simpa using hn.symm

/-- Single-qubit change-of-basis matrix `C` from `{I, {X,Y}, Z}` diagonal weights to
`V_T = span{T₁, T₂, T₃}`. -/
@[expose] def pauli3ToVTMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 1;
     0, 2, 0;
     1, 0, -1]

/-- Map a diagonal Pauli weight `w` to its `V_T^{⊗ n}` representation via `C^{⊗ n}`. -/
noncomputable def pauli3ToVT {n : ℕ} (w : (Fin n → Fin 4) → ℝ) : (Fin n → Fin 3) → ℝ :=
  fun s =>
    ∑ t : Fin n → Fin 3, (∏ i : Fin n, pauli3ToVTMat (s i) (t i)) * w (fun i => pauli3Rep (t i))

/-- **Exact `2^n`-scaled isometry**: on `Z`-invariant diagonal Pauli weights `u, w`,
`⟨pauli3ToVT u, pauli3ToVT w⟩_{V_T^{⊗ n}} = 2^n · ∑_p u(p) w(p)`. -/
theorem pauli3ToVT_dot {n : ℕ} {u w : (Fin n → Fin 4) → ℝ}
    (hu : IsZInvariant u) (hw : IsZInvariant w) :
    (∑ s : Fin n → Fin 3, pauli3ToVT u s * pauli3ToVT w s) =
      (2 : ℝ) ^ n * ∑ p : Fin n → Fin 4, u p * w p := by
  have h1 : ∀ a b : Fin 3,
      (∑ s : Fin 3, pauli3ToVTMat s a * pauli3ToVTMat s b) =
        if a = b then (if a = 1 then 4 else 2) else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_three, pauli3ToVTMat] <;> norm_num
  have hprod : ∀ t₁ t₂ : Fin n → Fin 3,
      (∑ s : Fin n → Fin 3,
        (∏ i : Fin n, pauli3ToVTMat (s i) (t₁ i)) * (∏ i : Fin n, pauli3ToVTMat (s i) (t₂ i))) =
      if t₁ = t₂ then ∏ i : Fin n, (if t₁ i = 1 then (4 : ℝ) else 2) else 0 := by
    intro t₁ t₂
    have hstep :
        (∑ s : Fin n → Fin 3,
          (∏ i : Fin n, pauli3ToVTMat (s i) (t₁ i)) * (∏ i : Fin n, pauli3ToVTMat (s i) (t₂ i))) =
        ∏ i : Fin n, ∑ a : Fin 3, pauli3ToVTMat a (t₁ i) * pauli3ToVTMat a (t₂ i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.prod_mul_distrib.symm
    rw [hstep]
    simp_rw [h1]
    by_cases h : t₁ = t₂
    · subst h; simp
    · simp only [h, ↓reduceIte]
      rcases Function.ne_iff.mp h with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hlhs : (∑ s : Fin n → Fin 3, pauli3ToVT u s * pauli3ToVT w s) =
      ∑ t : Fin n → Fin 3,
        (∏ i : Fin n, (if t i = 1 then (4 : ℝ) else 2)) *
          u (fun i => pauli3Rep (t i)) * w (fun i => pauli3Rep (t i)) := by
    unfold pauli3ToVT
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single t₁]
    · calc (∑ s : Fin n → Fin 3,
              (∏ i, pauli3ToVTMat (s i) (t₁ i)) * u (fun i => pauli3Rep (t₁ i)) *
                ((∏ i, pauli3ToVTMat (s i) (t₁ i)) * w (fun i => pauli3Rep (t₁ i))))
          = (∑ s : Fin n → Fin 3,
              (∏ i, pauli3ToVTMat (s i) (t₁ i)) * (∏ i, pauli3ToVTMat (s i) (t₁ i))) *
              u (fun i => pauli3Rep (t₁ i)) * w (fun i => pauli3Rep (t₁ i)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => by ring
        _ = _ := by rw [hprod t₁ t₁]; simp
    · intro t₂ _ hne
      calc (∑ s : Fin n → Fin 3,
              (∏ i, pauli3ToVTMat (s i) (t₁ i)) * u (fun i => pauli3Rep (t₁ i)) *
                ((∏ i, pauli3ToVTMat (s i) (t₂ i)) * w (fun i => pauli3Rep (t₂ i))))
          = (∑ s : Fin n → Fin 3,
              (∏ i, pauli3ToVTMat (s i) (t₁ i)) * (∏ i, pauli3ToVTMat (s i) (t₂ i))) *
              u (fun i => pauli3Rep (t₁ i)) * w (fun i => pauli3Rep (t₂ i)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => by ring
        _ = 0 := by rw [hprod t₁ t₂]; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs]
  have hfiber : ∀ t : Fin n → Fin 3,
      ((Finset.univ.filter fun p : Fin n → Fin 4 => (fun i => pauli3Class (p i)) = t).card : ℝ) =
        ∏ i : Fin n, (if t i = 1 then (2 : ℝ) else 1) := by
    intro t
    have hcard_eq : (Finset.univ.filter fun p : Fin n → Fin 4 =>
        (fun i => pauli3Class (p i)) = t) =
        Fintype.piFinset fun i : Fin n =>
          Finset.univ.filter fun a : Fin 4 => pauli3Class a = t i := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    rw [hcard_eq, Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnat : ∀ c : Fin 3,
        (Finset.univ.filter fun a : Fin 4 => pauli3Class a = c).card =
          if c = 1 then 2 else 1 := fun c => by fin_cases c <;> decide
    rw [hnat (t i)]
    split_ifs <;> norm_num
  have hrhs : (∑ p : Fin n → Fin 4, u p * w p) =
      ∑ t : Fin n → Fin 3,
        (∏ i : Fin n, (if t i = 1 then (2 : ℝ) else 1)) *
          u (fun i => pauli3Rep (t i)) * w (fun i => pauli3Rep (t i)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : Fin n → Fin 4 => fun i => pauli3Class (p i))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : Fin n → Fin 4 =>
        (fun i => pauli3Class (p i)) = t),
        u p * w p = u (fun i => pauli3Rep (t i)) * w (fun i => pauli3Rep (t i)) := by
      intro p hp
      have hpt := (Finset.mem_filter.mp hp).2
      have hcls : ∀ i, pauli3Class (p i) = pauli3Class (pauli3Rep (t i)) := fun i => by
        rw [congrFun hpt i]; generalize t i = c; fin_cases c <;> rfl
      rw [hu p _ hcls, hw p _ hcls]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber t, mul_assoc]
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h2pow : (2 : ℝ) ^ n * (∏ i : Fin n, (if t i = 1 then (2 : ℝ) else 1)) =
      ∏ i : Fin n, (if t i = 1 then (4 : ℝ) else 2) := by
    calc (2 : ℝ) ^ n * (∏ i : Fin n, (if t i = 1 then (2 : ℝ) else 1))
        = (∏ _i : Fin n, (2 : ℝ)) * (∏ i : Fin n, (if t i = 1 then (2 : ℝ) else 1)) := by simp
      _ = ∏ i : Fin n, ((2 : ℝ) * if t i = 1 then (2 : ℝ) else 1) := Finset.prod_mul_distrib.symm
      _ = ∏ i : Fin n, (if t i = 1 then (4 : ℝ) else 2) :=
          Finset.prod_congr rfl fun i _ => by split_ifs <;> norm_num
  calc (∏ i : Fin n, (if t i = 1 then (4 : ℝ) else 2)) *
          u (fun i => pauli3Rep (t i)) * w (fun i => pauli3Rep (t i))
      = (2 : ℝ) ^ n * (∏ i : Fin n, (if t i = 1 then (2 : ℝ) else 1)) *
          u (fun i => pauli3Rep (t i)) * w (fun i => pauli3Rep (t i)) := by rw [h2pow]
    _ = (2 : ℝ) ^ n * ((∏ i : Fin n, (if t i = 1 then (2 : ℝ) else 1)) *
          u (fun i => pauli3Rep (t i)) * w (fun i => pauli3Rep (t i))) := by ring

/-- `pauli3ToVT` maps the constant weight `1` to `2^n • v₁₂^{⊗ n}` and `δ_0` to `v₁₃^{⊗ n}`. -/
theorem pauli3ToVT_basis_E1 (n : ℕ) (s : Fin n → Fin 3) :
    ((pauli3ToVT (fun _ : Fin n → Fin 4 => (1 : ℝ)) s : ℝ) : ℂ) = (2 : ℂ) ^ n * vecV12Pow n s ∧
    ((pauli3ToVT (fun p : Fin n → Fin 4 => if p = 0 then (1 : ℝ) else 0) s : ℝ) : ℂ) =
      vecV13Pow n s := by
  constructor
  · unfold pauli3ToVT
    rw [vecV12Pow_apply]
    have hsum1 : ∀ a : Fin 3, (∑ b : Fin 3, pauli3ToVTMat a b) = 2 * vecV12 a := by
      intro a
      fin_cases a <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three,
          pauli3ToVTMat, vecV12_zero, vecV12_one, vecV12_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num)
    simp_rw [mul_one, ← Fintype.prod_sum, hsum1, Finset.prod_mul_distrib]
    simp [Complex.ofReal_prod]
  · unfold pauli3ToVT
    rw [vecV13Pow_apply]
    rw [Finset.sum_eq_single (0 : Fin n → Fin 3)]
    · have h0 : (fun i : Fin n => pauli3Rep ((0 : Fin n → Fin 3) i)) = 0 := by
        funext i; rfl
      rw [h0]; simp only [↓reduceIte, mul_one, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      generalize s i = a; fin_cases a <;> simp [pauli3ToVTMat]
    · intro t _ ht0
      have hne : (fun i : Fin n => pauli3Rep (t i)) ≠ 0 := by
        intro h; apply ht0; funext i
        have hi := congrFun h i
        generalize t i = c at hi ⊢; fin_cases c <;> simp [pauli3Rep] at hi ⊢
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Backward diagonal Pauli transfer of one HEA block `[R_Z(b), R_X(b), R_Z(b), CNOT(a → b)]`. -/
noncomputable def pauliBlock {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  diagAvgRot .Z b (diagAvgRot .X b (diagAvgRot .Z b (diagCnotPullback a b w)))

/-- Formula for `pauliBlock`. -/
theorem pauliBlock_eq {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    pauliBlock a b w =
      diagAvgRot .Z b (diagAvgRot .X b (diagAvgRot .Z b (diagCnotPullback a b w))) := by
  unfold pauliBlock; rfl

/-- `pauliBlock a b w` is always `Z`-invariant at `b`, and preserves `Z`-invariance at every
other qubit `q` (including `a`)! -/
theorem pauliBlock_isZInvariantAt {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    (w : (Fin n → Fin 4) → ℝ) :
    IsZInvariantAt b (pauliBlock a b w) ∧
    ∀ q : Fin n, IsZInvariantAt q w → IsZInvariantAt q (pauliBlock a b w) := by
  have hz_b : ∀ f : (Fin n → Fin 4) → ℝ, IsZInvariantAt b (diagAvgRot .Z b f) := by
    intro f p
    simp only [diagAvgRot_apply, Function.update_self, RotAxis.idx_Z, RotAxis.partner_Z_one,
      RotAxis.partner_Z_two, Function.update_idem, Fin.reduceEq, or_self, ↓reduceIte]
    ring
  have havg_pres : ∀ (ax : RotAxis) (r q : Fin n) (f : (Fin n → Fin 4) → ℝ),
      r ≠ q → IsZInvariantAt q f → IsZInvariantAt q (diagAvgRot ax r f) := by
    intro ax r q f hrq hqf p
    simp only [diagAvgRot_apply, Function.update_of_ne hrq]
    have hcomm : ∀ c d : Fin 4,
        Function.update (Function.update p q c) r d =
          Function.update (Function.update p r d) q c := fun c d =>
      Function.update_comm hrq.symm c d p
    split_ifs
    · exact hqf p
    · rw [hqf p, hcomm 1, hcomm 2, hqf _]
  refine ⟨hz_b _, fun q hq => ?_⟩
  by_cases hqb : q = b
  · subst hqb; exact hz_b _
  · unfold pauliBlock
    refine havg_pres .Z b q _ (Ne.symm hqb)
      (havg_pres .X b q _ (Ne.symm hqb) (havg_pres .Z b q _ (Ne.symm hqb) ?_))
    intro p
    by_cases hqa : q = a
    · subst hqa
      simp only [diagCnotPullback_apply, Function.update_self, Function.update_of_ne hne.symm]
      have hupd_eq : ∀ c₁ d₁ d₂ : Fin 4,
          Function.update (Function.update (Function.update p q c₁) q d₁) b d₂ =
            Function.update (Function.update p b d₂) q d₁ := by
        intro c₁ d₁ d₂
        rw [Function.update_idem, Function.update_comm hne]
      rw [hupd_eq 1, hupd_eq 2]
      generalize p b = pb
      fin_cases pb <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cnotPerm_one_left, cnotPerm_two_left]
      · exact hq _
      · exact hq _
      · exact (hq _).symm
      · exact (hq _).symm
    · simp only [diagCnotPullback_apply, Function.update_of_ne (Ne.symm hqa),
        Function.update_of_ne (Ne.symm hqb)]
      have hcomm1 : ∀ c : Fin 4,
          Function.update (Function.update (Function.update p q c) a (cnotPerm (p a, p b)).1) b
              (cnotPerm (p a, p b)).2 =
            Function.update
              (Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
                (cnotPerm (p a, p b)).2) q c := by
        intro c
        rw [Function.update_comm hqa, Function.update_comm hqb]
      rw [hcomm1 1, hcomm1 2]
      exact hq _

private def splitTwoEquiv3 {n : ℕ} (a b : Fin n) (hne : a ≠ b) :
    (Fin n → Fin 3) ≃ ({i : Fin n // i ≠ a ∧ i ≠ b} → Fin 3) × (Fin 3 × Fin 3) where
  toFun s := (fun i => s i.1, (s a, s b))
  invFun p i := if ha : i = a then p.2.1 else if hb : i = b then p.2.2 else p.1 ⟨i, ha, hb⟩
  left_inv s := by
    funext i
    by_cases ha : i = a
    · subst ha; simp
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb]
  right_inv p := by
    rcases p with ⟨r, ⟨u, w⟩⟩
    apply Prod.ext
    · funext ⟨i, ha, hb⟩; simp [ha, hb]
    · simp [hne.symm]

/-- Explicit `8`-scaled `9 × 9` integer lookup table of `pauliBlock` on `{I, XY, Z}²`. -/
private def pauliBlockMat8 : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ℤ
  | (0, 0), (0, 0) => 8
  | (0, 1), (0, 1) => 3 | (0, 1), (2, 1) => 3 | (0, 1), (2, 2) => 2
  | (0, 2), (0, 1) => 2 | (0, 2), (2, 1) => 2 | (0, 2), (2, 2) => 4
  | (1, 0), (1, 1) => 8
  | (1, 1), (1, 0) => 3 | (1, 1), (1, 1) => 2 | (1, 1), (1, 2) => 3
  | (1, 2), (1, 0) => 2 | (1, 2), (1, 1) => 4 | (1, 2), (1, 2) => 2
  | (2, 0), (2, 0) => 8
  | (2, 1), (0, 1) => 3 | (2, 1), (2, 1) => 3 | (2, 1), (0, 2) => 2
  | (2, 2), (0, 1) => 2 | (2, 2), (2, 1) => 2 | (2, 2), (0, 2) => 4
  | _, _ => 0

/-- Explicit `9 × 9` lookup table of `pauliBlock (0 : Fin 2) 1` on the `{I, XY, Z}²` basis. -/
private noncomputable def pauliBlockMat (r c : Fin 3 × Fin 3) : ℝ :=
  (pauliBlockMat8 r c : ℝ) / 8

private def pauli3ToVTMatZ : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 1 | 0, 2 => 1
  | 1, 1 => 2
  | 2, 0 => 1 | 2, 2 => -1
  | _, _ => 0

private def matrixEMZ4 (r c : Fin 3 × Fin 3) : ℤ :=
  if r.1 ≠ c.1 then 0
  else match r.1, r.2, c.2 with
    | 0, 0, 0 => 3 | 0, 0, 1 => 1 | 0, 0, 2 => 1
    | 0, 1, 0 => 1 | 0, 1, 1 => 3 | 0, 1, 2 => -1
    | 0, 2, 0 => 1 | 0, 2, 1 => -1 | 0, 2, 2 => 3
    | 1, 0, 0 => 1 | 1, 0, 1 => 3 | 1, 0, 2 => 0
    | 1, 1, 0 => 3 | 1, 1, 1 => 1 | 1, 1, 2 => 0
    | 1, 2, 0 => -1 | 1, 2, 1 => 1 | 1, 2, 2 => 0
    | 2, 0, 0 => 1 | 2, 0, 1 => 0 | 2, 0, 2 => 3
    | 2, 1, 0 => -1 | 2, 1, 1 => 0 | 2, 1, 2 => 1
    | 2, 2, 0 => 3 | 2, 2, 1 => 0 | 2, 2, 2 => 1

/-- **Exact intertwining theorem**: on every `Z`-invariant diagonal Pauli weight `w`,
`pauliBlock a b` corresponds identically under `pauli3ToVT` to `applyEMReal a b`! -/
theorem pauli3ToVT_pauliBlock {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    {w : (Fin n → Fin 4) → ℝ} (hw : IsZInvariant w) :
    pauli3ToVT (pauliBlock a b w) = applyEMReal a b (pauli3ToVT w) := by
  have hcZ : ∀ i j : Fin 3, pauli3ToVTMat i j = (pauli3ToVTMatZ i j : ℝ) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [pauli3ToVTMat, pauli3ToVTMatZ]
  have hemZ : ∀ r c : Fin 3 × Fin 3, matrixEM r c = (matrixEMZ4 r c : ℝ) / 4 := by
    rintro ⟨r1, r2⟩ ⟨c1, c2⟩
    by_cases h : r1 = c1
    · subst h
      fin_cases r1 <;> fin_cases r2 <;> fin_cases c2 <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, matrixEM_diag, matrixEMZ4,
          ne_eq, not_true_eq_false, ↓reduceIte]; norm_num)
    · rw [matrixEM_of_ne (r := (r1, r2)) (c := (c1, c2)) h]; simp [matrixEMZ4, h]
  have h2Z : ∀ sa sb ta tb : Fin 3,
      (∑ pa : Fin 3, ∑ pb : Fin 3,
        pauli3ToVTMatZ sa pa * pauli3ToVTMatZ sb pb * pauliBlockMat8 (pa, pb) (ta, tb)) =
      2 * ∑ ua : Fin 3, ∑ ub : Fin 3,
        matrixEMZ4 (sa, sb) (ua, ub) * (pauli3ToVTMatZ ua ta * pauli3ToVTMatZ ub tb) := by
    decide
  have h2 : ∀ (sa sb ta tb : Fin 3),
      (∑ pa : Fin 3, ∑ pb : Fin 3,
          pauli3ToVTMat sa pa * pauli3ToVTMat sb pb * pauliBlockMat (pa, pb) (ta, tb)) =
      ∑ ua : Fin 3, ∑ ub : Fin 3,
        matrixEM (sa, sb) (ua, ub) * (pauli3ToVTMat ua ta * pauli3ToVTMat ub tb) := by
    intro sa sb ta tb
    have hcast :
        (((∑ pa : Fin 3, ∑ pb : Fin 3,
            pauli3ToVTMatZ sa pa * pauli3ToVTMatZ sb pb *
              pauliBlockMat8 (pa, pb) (ta, tb)) : ℤ) : ℝ) =
        (((2 * ∑ ua : Fin 3, ∑ ub : Fin 3,
            matrixEMZ4 (sa, sb) (ua, ub) *
              (pauli3ToVTMatZ ua ta * pauli3ToVTMatZ ub tb)) : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) (h2Z sa sb ta tb)
    simp only [hcZ, hemZ, pauliBlockMat]
    have hL :
        (∑ pa : Fin 3, ∑ pb : Fin 3,
            (pauli3ToVTMatZ sa pa : ℝ) * (pauli3ToVTMatZ sb pb : ℝ) *
              ((pauliBlockMat8 (pa, pb) (ta, tb) : ℝ) / 8)) =
        (((∑ pa : Fin 3, ∑ pb : Fin 3,
            pauli3ToVTMatZ sa pa * pauli3ToVTMatZ sb pb *
              pauliBlockMat8 (pa, pb) (ta, tb)) : ℤ) : ℝ) / 8 := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]
    have hR :
        (∑ ua : Fin 3, ∑ ub : Fin 3,
            ((matrixEMZ4 (sa, sb) (ua, ub) : ℝ) / 4) *
              ((pauli3ToVTMatZ ua ta : ℝ) * (pauli3ToVTMatZ ub tb : ℝ))) =
        (((2 * ∑ ua : Fin 3, ∑ ub : Fin 3,
            matrixEMZ4 (sa, sb) (ua, ub) *
              (pauli3ToVTMatZ ua ta * pauli3ToVTMatZ ub tb)) : ℤ) : ℝ) / 8 := by
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ua _ => Finset.sum_congr rfl fun ub _ => by ring
    rw [hL, hR, hcast]
  let e := splitTwoEquiv3 a b hne
  have hpb_local : ∀ (p : Fin n → Fin 4),
      pauliBlock a b w p =
        ∑ ta : Fin 3, ∑ tb : Fin 3,
          pauliBlockMat (pauli3Class (p a), pauli3Class (p b)) (ta, tb) *
          w (Function.update (Function.update p a (pauli3Rep ta)) b (pauli3Rep tb)) := by
    intro p
    let W : Fin 3 → Fin 3 → ℝ := fun ta tb =>
      w (Function.update (Function.update p a (pauli3Rep ta)) b (pauli3Rep tb))
    have hW : ∀ (q0 q1 : Fin 4),
        w (Function.update (Function.update p a q0) b q1) =
          W (pauli3Class q0) (pauli3Class q1) := by
      intro q0 q1
      refine hw _ _ fun i => ?_
      by_cases hib : i = b
      · subst hib; simp only [Function.update_self]
        generalize q1 = x; fin_cases x <;> rfl
      · by_cases hia : i = a
        · subst hia; simp only [Function.update_of_ne hib, Function.update_self]
          generalize q0 = x; fin_cases x <;> rfl
        · simp [Function.update_of_ne hib, Function.update_of_ne hia]
    let stepR : RotAxis → (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := fun ax g x y =>
      if y = 0 ∨ y = ax.idx then g x y else (g x y + g x (ax.partner y)) / 2
    let stepZ : RotAxis → (Fin 4 → Fin 4 → ℤ) → Fin 4 → Fin 4 → ℤ := fun ax g x y =>
      if y = 0 ∨ y = ax.idx then 2 * g x y else g x y + g x (ax.partner y)
    have hcn_step : ∀ (f : (Fin n → Fin 4) → ℝ) (g : Fin 4 → Fin 4 → ℝ),
        (∀ x y, f (Function.update (Function.update p a x) b y) = g x y) →
        ∀ x y, diagCnotPullback a b f (Function.update (Function.update p a x) b y) =
          g (cnotPerm (x, y)).1 (cnotPerm (x, y)).2 := by
      intro f g hfg x y
      rw [diagCnotPullback_apply]
      have ha : Function.update (Function.update p a x) b y a = x := by
        simp [Function.update_of_ne hne]
      have hb : Function.update (Function.update p a x) b y b = y := by simp
      rw [ha, hb]
      have hupd :
          Function.update (Function.update (Function.update (Function.update p a x) b y)
              a (cnotPerm (x, y)).1) b (cnotPerm (x, y)).2 =
            Function.update (Function.update p a (cnotPerm (x, y)).1) b (cnotPerm (x, y)).2 := by
        funext i
        by_cases hib : i = b
        · subst hib; simp
        · by_cases hia : i = a
          · subst hia; simp [hib]
          · simp [hia, hib]
      rw [hupd, hfg]
    have havg_step : ∀ (ax : RotAxis) (f : (Fin n → Fin 4) → ℝ) (g : Fin 4 → Fin 4 → ℝ),
        (∀ x y, f (Function.update (Function.update p a x) b y) = g x y) →
        ∀ x y, diagAvgRot ax b f (Function.update (Function.update p a x) b y) =
          stepR ax g x y := by
      intro ax f g hfg x y
      rw [diagAvgRot_apply]
      simp only [Function.update_self, Function.update_idem, hfg, stepR]
      split_ifs <;> ring
    have hpb_eq : pauliBlock a b w p =
        stepR .Z (stepR .X (stepR .Z
          (fun x y => W (pauli3Class (cnotPerm (x, y)).1) (pauli3Class (cnotPerm (x, y)).2))))
          (p a) (p b) := by
      have hp_id : Function.update (Function.update p a (p a)) b (p b) = p := by
        simp
      have h1 := hcn_step w (fun x y => W (pauli3Class x) (pauli3Class y)) hW
      have h2' := havg_step .Z _ _ h1
      have h3' := havg_step .X _ _ h2'
      have h4' := havg_step .Z _ _ h3'
      have h5 := h4' (p a) (p b)
      rw [hp_id] at h5
      exact h5
    have hstepR_sum : ∀ {ι : Type} (ax : RotAxis) (S : Finset ι) (c : ι → ℝ)
        (g : ι → Fin 4 → Fin 4 → ℝ),
        stepR ax (fun u v => ∑ i ∈ S, c i * g i u v) =
          fun u v => ∑ i ∈ S, c i * stepR ax (g i) u v := by
      intro ι ax S c g; funext x y
      simp only [stepR]
      split_ifs
      · rfl
      · rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
    have hstepR_div : ∀ (ax : RotAxis) (g : Fin 4 → Fin 4 → ℤ) (d : ℝ),
        stepR ax (fun u v => (g u v : ℝ) / d) = fun u v => (stepZ ax g u v : ℝ) / (2 * d) := by
      intro ax g d; funext x y
      simp only [stepR, stepZ]
      split_ifs
      · push_cast; ring
      · push_cast; ring
    let basisZ : Fin 3 → Fin 3 → Fin 4 → Fin 4 → ℤ := fun ta tb x y =>
      if pauli3Class (cnotPerm (x, y)).1 = ta ∧ pauli3Class (cnotPerm (x, y)).2 = tb then 1 else 0
    have hdec : ∀ pa pb : Fin 4, ∀ ta tb : Fin 3,
        stepZ .Z (stepZ .X (stepZ .Z (basisZ ta tb))) pa pb =
          pauliBlockMat8 (pauli3Class pa, pauli3Class pb) (ta, tb) := by
      decide
    have hW_exp : (fun x y => W (pauli3Class (cnotPerm (x, y)).1)
          (pauli3Class (cnotPerm (x, y)).2)) =
        fun x y => ∑ t : Fin 3 × Fin 3, W t.1 t.2 * ((basisZ t.1 t.2 x y : ℝ) / 1) := by
      funext x y
      rw [Finset.sum_eq_single (pauli3Class (cnotPerm (x, y)).1, pauli3Class (cnotPerm (x, y)).2)]
      · simp [basisZ]
      · rintro ⟨ta, tb⟩ _ hne'
        have hnot : ¬(pauli3Class (cnotPerm (x, y)).1 = ta ∧
            pauli3Class (cnotPerm (x, y)).2 = tb) := fun ⟨h1, h2⟩ =>
          hne' (Prod.ext h1.symm h2.symm)
        simp [basisZ, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpb_eq, hW_exp, hstepR_sum, hstepR_sum, hstepR_sum]
    dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ta _ => Finset.sum_congr rfl fun tb _ => ?_
    rw [hstepR_div, hstepR_div, hstepR_div]
    dsimp only [W]
    rw [hdec, pauliBlockMat]
    ring
  funext s
  unfold pauli3ToVT
  rw [applyEMReal_apply]
  have hprod_split : ∀ (f : Fin n → ℝ),
      (∏ i : Fin n, f i) =
        f a * f b * ∏ i : {i : Fin n // i ≠ a ∧ i ≠ b}, f i.1 := by
    intro f
    have hmem2 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _ hmem2, ← mul_assoc]
    congr 1
    refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
        (Finset.mem_erase.mp hi).1⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
    · intro ⟨i, hia, hib⟩ _
      exact ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ _⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  have hrhs :
      (∑ u : Fin 3, ∑ v : Fin 3,
        matrixEM (s a, s b) (u, v) *
          ∑ t : Fin n → Fin 3,
            (∏ i : Fin n, pauli3ToVTMat (Function.update (Function.update s a u) b v i) (t i)) *
              w (fun i => pauli3Rep (t i))) =
      ∑ r : {i : Fin n // i ≠ a ∧ i ≠ b} → Fin 3,
        (∏ i : {i : Fin n // i ≠ a ∧ i ≠ b}, pauli3ToVTMat (s i.1) (r i)) *
          ∑ ta : Fin 3, ∑ tb : Fin 3,
            (∑ ua : Fin 3, ∑ ub : Fin 3,
              matrixEM (s a, s b) (ua, ub) * (pauli3ToVTMat ua ta * pauli3ToVTMat ub tb)) *
            w (fun i => pauli3Rep (e.symm (r, (ta, tb)) i)) := by
    have hinner : ∀ ua ub : Fin 3,
        (∑ t : Fin n → Fin 3,
          (∏ i : Fin n, pauli3ToVTMat (Function.update (Function.update s a ua) b ub i) (t i)) *
            w (fun i => pauli3Rep (t i))) =
        ∑ r : {i : Fin n // i ≠ a ∧ i ≠ b} → Fin 3,
          ∑ ta : Fin 3, ∑ tb : Fin 3,
            (pauli3ToVTMat ua ta * pauli3ToVTMat ub tb *
              ∏ i : {i : Fin n // i ≠ a ∧ i ≠ b}, pauli3ToVTMat (s i.1) (r i)) *
            w (fun i => pauli3Rep (e.symm (r, (ta, tb)) i)) := by
      intro ua ub
      rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ta _ => Finset.sum_congr rfl fun tb _ => ?_
      rw [hprod_split]
      have ha : e.symm (r, (ta, tb)) a = ta := by simp [e, splitTwoEquiv3]
      have hb : e.symm (r, (ta, tb)) b = tb := by simp [e, splitTwoEquiv3, hne.symm]
      simp only [Function.update_of_ne hne, Function.update_self, ha, hb]
      congr 2
      refine Finset.prod_congr rfl fun ⟨i, hia, hib⟩ _ => ?_
      simp [e, splitTwoEquiv3, hia, hib]
    simp_rw [hinner, Finset.mul_sum]
    conv_lhs => enter [2, ua]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    conv_lhs => enter [2, ua]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ta _ => ?_
    conv_lhs => enter [2, ua]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tb _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ua _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ub _ => by ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  have hrep_cls : ∀ c : Fin 3, pauli3Class (pauli3Rep c) = c := fun c => by fin_cases c <;> rfl
  have hlhs_r :
      (∑ pa : Fin 3, ∑ pb : Fin 3,
        (∏ i : Fin n, pauli3ToVTMat (s i) (e.symm (r, (pa, pb)) i)) *
          pauliBlock a b w (fun i => pauli3Rep (e.symm (r, (pa, pb)) i))) =
      (∏ i : {i : Fin n // i ≠ a ∧ i ≠ b}, pauli3ToVTMat (s i.1) (r i)) *
        ∑ ta : Fin 3, ∑ tb : Fin 3,
          (∑ pa : Fin 3, ∑ pb : Fin 3,
            pauli3ToVTMat (s a) pa * pauli3ToVTMat (s b) pb * pauliBlockMat (pa, pb) (ta, tb)) *
          w (fun i => pauli3Rep (e.symm (r, (ta, tb)) i)) := by
    have hterm : ∀ pa pb : Fin 3,
        (∏ i : Fin n, pauli3ToVTMat (s i) (e.symm (r, (pa, pb)) i)) *
          pauliBlock a b w (fun i => pauli3Rep (e.symm (r, (pa, pb)) i)) =
        ∑ ta : Fin 3, ∑ tb : Fin 3,
          (∏ i : {i : Fin n // i ≠ a ∧ i ≠ b}, pauli3ToVTMat (s i.1) (r i)) *
            (pauli3ToVTMat (s a) pa * pauli3ToVTMat (s b) pb * pauliBlockMat (pa, pb) (ta, tb)) *
            w (fun i => pauli3Rep (e.symm (r, (ta, tb)) i)) := by
      intro pa pb
      rw [hprod_split, hpb_local]
      have ha : e.symm (r, (pa, pb)) a = pa := by simp [e, splitTwoEquiv3]
      have hb : e.symm (r, (pa, pb)) b = pb := by simp [e, splitTwoEquiv3, hne.symm]
      have hrest : (∏ i : {i : Fin n // i ≠ a ∧ i ≠ b},
          pauli3ToVTMat (s i.1) (e.symm (r, (pa, pb)) i.1)) =
          ∏ i : {i : Fin n // i ≠ a ∧ i ≠ b}, pauli3ToVTMat (s i.1) (r i) :=
        Finset.prod_congr rfl fun ⟨i, hia, hib⟩ _ => by simp [e, splitTwoEquiv3, hia, hib]
      rw [ha, hb, hrest, hrep_cls, hrep_cls, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ta _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun tb _ => ?_
      have hupd_eq :
          Function.update (Function.update (fun i => pauli3Rep (e.symm (r, (pa, pb)) i)) a
            (pauli3Rep ta)) b (pauli3Rep tb) =
          fun i => pauli3Rep (e.symm (r, (ta, tb)) i) := by
        funext i
        by_cases hib : i = b
        · subst hib; simp [e, splitTwoEquiv3, hne.symm]
        · by_cases hia : i = a
          · subst hia; simp [e, splitTwoEquiv3, hib]
          · simp [e, splitTwoEquiv3, hia, hib]
      rw [hupd_eq]; ring
    simp_rw [hterm]
    conv_lhs => enter [2, pa]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ta _ => ?_
    conv_lhs => enter [2, pa]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun tb _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pa _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pb _ => by ring
  rw [hlhs_r]
  congr 1
  refine Finset.sum_congr rfl fun ta _ => Finset.sum_congr rfl fun tb _ => ?_
  rw [h2 (s a) (s b) ta tb]

/-- Recursive chain of `pauliBlock`s for one full HEA layer. -/
noncomputable def pauliLayerAux (n : ℕ) (hn : 2 ≤ n) :
    (r : ℕ) → r ≤ n → ((Fin n → Fin 4) → ℝ) → ((Fin n → Fin 4) → ℝ)
  | 0, _, w => w
  | r + 1, hr, w =>
      let k : Fin n := ⟨r, by omega⟩
      pauliBlock k (nextIdx n hn k) (pauliLayerAux n hn r (by omega) w)

/-- Base case for `pauliLayerAux`. -/
theorem pauliLayerAux_zero (n : ℕ) (hn : 2 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    pauliLayerAux n hn 0 (Nat.zero_le n) w = w := by rfl

/-- Step case for `pauliLayerAux`. -/
theorem pauliLayerAux_succ (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : r + 1 ≤ n)
    (w : (Fin n → Fin 4) → ℝ) :
    pauliLayerAux n hn (r + 1) hr w =
      pauliBlock ⟨r, by omega⟩ (nextIdx n hn ⟨r, by omega⟩)
        (pauliLayerAux n hn r (by omega) w) := by rfl

/-- Full HEA layer operator `pauliLayerLT` on diagonal Pauli weights `(Fin n → Fin 4) → ℝ`. -/
noncomputable def pauliLayerLT (n : ℕ) (hn : 2 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  pauliLayerAux n hn n le_rfl w

/-- Formula for `pauliLayerLT`. -/
theorem pauliLayerLT_eq (n : ℕ) (hn : 2 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    pauliLayerLT n hn w = pauliLayerAux n hn n le_rfl w := by rfl

/-- Adjoint of one HEA block on `(Fin n → Fin 4) → ℝ`. -/
noncomputable def pauliBlockAdj {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  diagCnotPullback a b (diagAvgRot .Z b (diagAvgRot .X b (diagAvgRot .Z b w)))

/-- Formula for `pauliBlockAdj`. -/
theorem pauliBlockAdj_eq {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    pauliBlockAdj a b w =
      diagCnotPullback a b (diagAvgRot .Z b (diagAvgRot .X b (diagAvgRot .Z b w))) := by rfl

/-- Recursive adjoint chain for `pauliLayerLT`. -/
noncomputable def pauliLayerAdjAux (n : ℕ) (hn : 2 ≤ n) :
    (r : ℕ) → r ≤ n → ((Fin n → Fin 4) → ℝ) → ((Fin n → Fin 4) → ℝ)
  | 0, _, w => w
  | r + 1, hr, w =>
      let k : Fin n := ⟨r, by omega⟩
      pauliLayerAdjAux n hn r (by omega) (pauliBlockAdj k (nextIdx n hn k) w)

/-- Adjoint of `pauliLayerLT` with respect to `pauliDot`. -/
noncomputable def pauliLayerAdj (n : ℕ) (hn : 2 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  pauliLayerAdjAux n hn n le_rfl w

/-- `pauliLayerLT n hn w` is always `Z`-invariant on all `n` qubits! -/
theorem pauliLayerLT_isZInvariant (n : ℕ) (hn : 2 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    IsZInvariant (pauliLayerLT n hn w) := by
  have hstep : ∀ (r : ℕ) (hr : r ≤ n) (q : Fin n),
      (∃ k : Fin n, k.1 < r ∧ nextIdx n hn k = q) →
      IsZInvariantAt q (pauliLayerAux n hn r hr w) := by
    intro r hr
    induction r with
    | zero => rintro q ⟨k, hk, _⟩; omega
    | succ r ih =>
      rintro q ⟨k, hk, hkq⟩
      rw [pauliLayerAux_succ]
      let kr : Fin n := ⟨r, by omega⟩
      by_cases hkr : k.1 < r
      · exact (pauliBlock_isZInvariantAt kr (nextIdx n hn kr) (nextIdx_ne hn kr) _).2 q
          (ih (by omega) q ⟨k, hkr, hkq⟩)
      · have heq : k = kr := Fin.ext (by dsimp [kr]; omega)
        rw [← hkq, heq]
        exact (pauliBlock_isZInvariantAt kr (nextIdx n hn kr) (nextIdx_ne hn kr) _).1
  refine isZInvariant_of_forall_at fun q => hstep n le_rfl q ?_
  by_cases hq0 : q.1 = 0
  · refine ⟨⟨n - 1, by omega⟩, by omega, Fin.ext ?_⟩
    simp only [nextIdx_val, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self, hq0]
  · refine ⟨⟨q.1 - 1, by omega⟩, by omega, Fin.ext ?_⟩
    simp only [nextIdx_val, Nat.sub_add_cancel (by omega : 1 ≤ q.1), Nat.mod_eq_of_lt q.2]

/-- Exact intertwining between `pauliLayerLT` (on `Z`-invariant weights) and `layerTransferLT`. -/
theorem pauli3ToVT_pauliLayerLT (n : ℕ) (hn : 2 ≤ n) {w : (Fin n → Fin 4) → ℝ}
    (hw : IsZInvariant w) :
    (fun s => (pauli3ToVT (pauliLayerLT n hn w) s : ℂ)) =
      layerTransferLT n hn (fun s => (pauli3ToVT w s : ℂ)) := by
  have hstep : ∀ (r : ℕ) (hr : r ≤ n),
      IsZInvariant (pauliLayerAux n hn r hr w) ∧
      (fun s => (pauli3ToVT (pauliLayerAux n hn r hr w) s : ℂ)) =
        applyEMChain n hn r hr (fun s => (pauli3ToVT w s : ℂ)) := by
    intro r hr
    induction r with
    | zero => exact ⟨hw, by rw [pauliLayerAux_zero, applyEMChain_zero]⟩
    | succ r ih =>
      rcases ih (by omega) with ⟨hzr, heqr⟩
      let kr : Fin n := ⟨r, by omega⟩
      have hzin : IsZInvariant (pauliLayerAux n hn (r + 1) hr w) := by
        refine isZInvariant_of_forall_at fun q =>
          (pauliBlock_isZInvariantAt kr (nextIdx n hn kr) (nextIdx_ne hn kr) _).2 q ?_
        intro p; exact hzr _ _ fun i => by
          by_cases hi : i = q
          · subst hi; simp [pauli3Class]
          · simp [Function.update_of_ne hi]
      refine ⟨hzin, ?_⟩
      rw [pauliLayerAux_succ, applyEMChain_succ]
      rw [pauli3ToVT_pauliBlock ⟨r, by omega⟩ (nextIdx n hn ⟨r, by omega⟩) (nextIdx_ne hn _) hzr,
        ← heqr]
      funext s; rw [applyEMReal_apply, applyEM_apply]
      simp [Complex.ofReal_sum]
  rw [pauliLayerLT_eq, layerTransferLT_apply]
  exact (hstep n le_rfl).2

/-- Euclidean inner product on `(Fin n → Fin 4) → ℝ`. -/
def pauliDot {n : ℕ} (u v : (Fin n → Fin 4) → ℝ) : ℝ :=
  ∑ p : Fin n → Fin 4, u p * v p

/-- Formula for `pauliDot`. -/
theorem pauliDot_eq {n : ℕ} (u v : (Fin n → Fin 4) → ℝ) :
    pauliDot u v = ∑ p : Fin n → Fin 4, u p * v p := by rfl

/-- `diagAvgRot` is self-adjoint with respect to `pauliDot`. -/
theorem diagAvgRot_selfAdjoint {n : ℕ} (ax : RotAxis) (q : Fin n)
    (u v : (Fin n → Fin 4) → ℝ) :
    pauliDot (diagAvgRot ax q u) v = pauliDot u (diagAvgRot ax q v) := by
  let peq : (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
    { toFun := fun p => Function.update p q (ax.partner (p q))
      invFun := fun p => Function.update p q (ax.partner (p q))
      left_inv := fun p => by
        funext i; by_cases hi : i = q
        · subst hi; simp only [Function.update_self]
          generalize p i = a; cases ax <;> fin_cases a <;> rfl
        · simp [Function.update_of_ne hi]
      right_inv := fun p => by
        funext i; by_cases hi : i = q
        · subst hi; simp only [Function.update_self]
          generalize p i = a; cases ax <;> fin_cases a <;> rfl
        · simp [Function.update_of_ne hi] }
  have hpart_fix : ∀ a : Fin 4, (ax.partner a = 0 ∨ ax.partner a = ax.idx) ↔
      (a = 0 ∨ a = ax.idx) := by
    intro a; cases ax <;> fin_cases a <;> simp
  have hswap : (∑ p : Fin n → Fin 4,
      (if p q = 0 ∨ p q = ax.idx then (0 : ℝ)
       else (1 / 2) * u (Function.update p q (ax.partner (p q))) * v p)) =
      ∑ p : Fin n → Fin 4,
        (if p q = 0 ∨ p q = ax.idx then (0 : ℝ)
         else (1 / 2) * u p * v (Function.update p q (ax.partner (p q)))) := by
    refine Fintype.sum_equiv peq _ _ fun p => ?_
    have hq : peq p q = ax.partner (p q) := by simp [peq]
    have hinv : Function.update (peq p) q (ax.partner (peq p q)) = p := peq.left_inv p
    have h1 : peq p = Function.update p q (ax.partner (p q)) := rfl
    rw [hinv, hq]; simp only [hpart_fix, h1]
  unfold pauliDot
  have hl : (∑ p : Fin n → Fin 4, diagAvgRot ax q u p * v p) =
      (∑ p : Fin n → Fin 4, if p q = 0 ∨ p q = ax.idx then u p * v p else (1 / 2) * u p * v p) +
      (∑ p : Fin n → Fin 4, if p q = 0 ∨ p q = ax.idx then 0
        else (1 / 2) * u (Function.update p q (ax.partner (p q))) * v p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [diagAvgRot_apply]; split_ifs <;> ring
  have hr : (∑ p : Fin n → Fin 4, u p * diagAvgRot ax q v p) =
      (∑ p : Fin n → Fin 4, if p q = 0 ∨ p q = ax.idx then u p * v p else (1 / 2) * u p * v p) +
      (∑ p : Fin n → Fin 4, if p q = 0 ∨ p q = ax.idx then 0
        else (1 / 2) * u p * v (Function.update p q (ax.partner (p q)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [diagAvgRot_apply]; split_ifs <;> ring
  rw [hl, hr, hswap]

/-- `diagCnotPullback` is self-adjoint with respect to `pauliDot`. -/
theorem diagCnotPullback_selfAdjoint {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    (u v : (Fin n → Fin 4) → ℝ) :
    pauliDot (diagCnotPullback a b u) v = pauliDot u (diagCnotPullback a b v) := by
  let ceq : (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
    { toFun := fun p => Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
        (cnotPerm (p a, p b)).2
      invFun := fun p => Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
        (cnotPerm (p a, p b)).2
      left_inv := fun p => by
        funext i
        simp only [Function.update_of_ne hne, Function.update_self]
        have hin : cnotPerm (cnotPerm (p a, p b)) = (p a, p b) := by
          generalize p a = x, p b = y; fin_cases x <;> fin_cases y <;> rfl
        by_cases hib : i = b
        · subst hib; simp only [Function.update_self]; exact congrArg Prod.snd hin
        · by_cases hia : i = a
          · subst hia; simp only [Function.update_of_ne hib, Function.update_self]
            exact congrArg Prod.fst hin
          · simp [Function.update_of_ne hib, Function.update_of_ne hia]
      right_inv := fun p => by
        funext i
        simp only [Function.update_of_ne hne, Function.update_self]
        have hin : cnotPerm (cnotPerm (p a, p b)) = (p a, p b) := by
          generalize p a = x, p b = y; fin_cases x <;> fin_cases y <;> rfl
        by_cases hib : i = b
        · subst hib; simp only [Function.update_self]; exact congrArg Prod.snd hin
        · by_cases hia : i = a
          · subst hia; simp only [Function.update_of_ne hib, Function.update_self]
            exact congrArg Prod.fst hin
          · simp [Function.update_of_ne hib, Function.update_of_ne hia] }
  unfold pauliDot
  refine Fintype.sum_equiv ceq _ _ fun p => ?_
  have h1 : diagCnotPullback a b u p = u (ceq p) := by rw [diagCnotPullback_apply]; rfl
  have h2 : diagCnotPullback a b v (ceq p) = v p := by
    rw [diagCnotPullback_apply]; exact congrArg v (ceq.left_inv p)
  rw [h1, h2]

/-- `diagDerivRot` is self-adjoint with respect to `pauliDot`. -/
theorem diagDerivRot_selfAdjoint {n : ℕ} (ax : RotAxis) (q : Fin n)
    (u v : (Fin n → Fin 4) → ℝ) :
    pauliDot (diagDerivRot ax q u) v = pauliDot u (diagDerivRot ax q v) := by
  have h1 : ∀ f : (Fin n → Fin 4) → ℝ,
      diagDerivRot ax q f =
        fun p => if p q = 0 ∨ p q = ax.idx then 0 else diagAvgRot ax q f p := by
    intro f; funext p; rw [diagDerivRot_apply, diagAvgRot_apply]; split_ifs <;> rfl
  let mask : ((Fin n → Fin 4) → ℝ) → (Fin n → Fin 4) → ℝ :=
    fun f p => if p q = 0 ∨ p q = ax.idx then 0 else f p
  have hcomm : ∀ f, diagAvgRot ax q (mask f) = mask (diagAvgRot ax q f) := by
    intro f; funext p
    have hpf : ∀ a : Fin 4, (ax.partner a = 0 ∨ ax.partner a = ax.idx) ↔
        (a = 0 ∨ a = ax.idx) := by
      intro a; cases ax <;> fin_cases a <;> simp
    simp only [mask, diagAvgRot_apply, Function.update_self, hpf]
    split_ifs <;> rfl
  calc pauliDot (diagDerivRot ax q u) v
      = pauliDot (diagAvgRot ax q (mask u)) v := by
        unfold pauliDot; refine Finset.sum_congr rfl fun p _ => by rw [hcomm, h1]
    _ = pauliDot (mask u) (diagAvgRot ax q v) := diagAvgRot_selfAdjoint ax q _ _
    _ = pauliDot u (diagDerivRot ax q v) := by
        unfold pauliDot; refine Finset.sum_congr rfl fun p _ => by
          rw [h1]; simp only [mask]; split_ifs <;> ring

/-- `pauliLayerAdj` is the exact `pauliDot`-adjoint of `pauliLayerLT`. -/
theorem pauliLayerLT_adjoint (n : ℕ) (hn : 2 ≤ n) (u v : (Fin n → Fin 4) → ℝ) :
    pauliDot (pauliLayerLT n hn u) v = pauliDot u (pauliLayerAdj n hn v) := by
  have hstep : ∀ (r : ℕ) (hr : r ≤ n) (u v : (Fin n → Fin 4) → ℝ),
      pauliDot (pauliLayerAux n hn r hr u) v = pauliDot u (pauliLayerAdjAux n hn r hr v) := by
    intro r hr
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro u v
      let k : Fin n := ⟨r, by omega⟩
      simp only [pauliLayerAux, pauliLayerAdjAux, pauliBlock, pauliBlockAdj]
      rw [diagAvgRot_selfAdjoint, diagAvgRot_selfAdjoint, diagAvgRot_selfAdjoint,
        diagCnotPullback_selfAdjoint k (nextIdx n hn k) (nextIdx_ne hn k)]
      exact ih (by omega) u _
  exact hstep n le_rfl u v

/-- `diagAvgRot` is an `ℓ²`-contraction on `(Fin n → Fin 4) → ℝ`. -/
theorem diagAvgRot_normSq_le {n : ℕ} (ax : RotAxis) (q : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (∑ p : Fin n → Fin 4, (diagAvgRot ax q w p) ^ 2) ≤ ∑ p : Fin n → Fin 4, (w p) ^ 2 := by
  let peq : (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
    { toFun := fun p => Function.update p q (ax.partner (p q))
      invFun := fun p => Function.update p q (ax.partner (p q))
      left_inv := fun p => by
        funext i; by_cases hi : i = q
        · subst hi; simp only [Function.update_self]
          generalize p i = a; cases ax <;> fin_cases a <;> rfl
        · simp [Function.update_of_ne hi]
      right_inv := fun p => by
        funext i; by_cases hi : i = q
        · subst hi; simp only [Function.update_self]
          generalize p i = a; cases ax <;> fin_cases a <;> rfl
        · simp [Function.update_of_ne hi] }
  have hpart_fix : ∀ a : Fin 4, (ax.partner a = 0 ∨ ax.partner a = ax.idx) ↔
      (a = 0 ∨ a = ax.idx) := by
    intro a; cases ax <;> fin_cases a <;> simp
  have hsq_eq : (∑ p : Fin n → Fin 4, if p q = 0 ∨ p q = ax.idx then (0 : ℝ)
      else (w (Function.update p q (ax.partner (p q)))) ^ 2) =
      ∑ p : Fin n → Fin 4, if p q = 0 ∨ p q = ax.idx then (0 : ℝ) else (w p) ^ 2 := by
    refine Fintype.sum_equiv peq _ _ fun p => ?_
    have hq : peq p q = ax.partner (p q) := by simp [peq]
    have h1 : peq p = Function.update p q (ax.partner (p q)) := rfl
    rw [hq]; simp only [hpart_fix, h1]
  have hdiff : (∑ p : Fin n → Fin 4, (w p) ^ 2) -
      (∑ p : Fin n → Fin 4, (diagAvgRot ax q w p) ^ 2) =
      (1 / 4 : ℝ) * ∑ p : Fin n → Fin 4,
        if p q = 0 ∨ p q = ax.idx then 0
        else (w p - w (Function.update p q (ax.partner (p q)))) ^ 2 := by
    have h1 : (∑ p : Fin n → Fin 4, (w p) ^ 2) -
        (∑ p : Fin n → Fin 4, (diagAvgRot ax q w p) ^ 2) -
        (1 / 4 : ℝ) * (∑ p : Fin n → Fin 4,
          if p q = 0 ∨ p q = ax.idx then 0
          else (w p - w (Function.update p q (ax.partner (p q)))) ^ 2) =
        (1 / 2 : ℝ) *
          ((∑ p : Fin n → Fin 4, if p q = 0 ∨ p q = ax.idx then (0 : ℝ) else (w p) ^ 2) -
          (∑ p : Fin n → Fin 4, if p q = 0 ∨ p q = ax.idx then (0 : ℝ)
            else (w (Function.update p q (ax.partner (p q)))) ^ 2)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [diagAvgRot_apply]; split_ifs <;> ring
    rw [hsq_eq, sub_self, mul_zero] at h1
    linarith
  have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ p : Fin n → Fin 4,
      if p q = 0 ∨ p q = ax.idx then 0
      else (w p - w (Function.update p q (ax.partner (p q)))) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => by split_ifs <;> positivity)
  linarith

/-- `diagCnotPullback` is an `ℓ²`-isometry on `(Fin n → Fin 4) → ℝ`. -/
theorem diagCnotPullback_normSq {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    (w : (Fin n → Fin 4) → ℝ) :
    (∑ p : Fin n → Fin 4, (diagCnotPullback a b w p) ^ 2) = ∑ p : Fin n → Fin 4, (w p) ^ 2 := by
  have h1 : ∀ f : (Fin n → Fin 4) → ℝ, (∑ p, (f p) ^ 2) = pauliDot f f := fun f => by
    unfold pauliDot; refine Finset.sum_congr rfl fun _ _ => sq _
  rw [h1, h1, diagCnotPullback_selfAdjoint a b hne]
  have hinv : diagCnotPullback a b (diagCnotPullback a b w) = w := by
    funext p; simp only [diagCnotPullback_apply, Function.update_of_ne hne, Function.update_self]
    have hin : cnotPerm (cnotPerm (p a, p b)) = (p a, p b) := by
      generalize p a = x, p b = y; fin_cases x <;> fin_cases y <;> rfl
    congr 1; funext i
    by_cases hib : i = b
    · subst hib; simp only [Function.update_self]; exact congrArg Prod.snd hin
    · by_cases hia : i = a
      · subst hia; simp only [Function.update_of_ne hib, Function.update_self]
        exact congrArg Prod.fst hin
      · simp [Function.update_of_ne hib, Function.update_of_ne hia]
  rw [hinv]

/-- `pauliLayerLT n hn` is an `ℓ²`-contraction and preserves `w 0` and `∑ p, w p`. -/
theorem pauliLayerLT_basic (n : ℕ) (hn : 2 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    (∑ p : Fin n → Fin 4, (pauliLayerLT n hn w p) ^ 2) ≤ ∑ p : Fin n → Fin 4, (w p) ^ 2 ∧
    pauliLayerLT n hn w 0 = w 0 ∧
    (∑ p : Fin n → Fin 4, pauliLayerLT n hn w p) = ∑ p : Fin n → Fin 4, w p := by
  have hblk : ∀ (a b : Fin n) (hne : a ≠ b) (f : (Fin n → Fin 4) → ℝ),
      (∑ p, (pauliBlock a b f p) ^ 2) ≤ ∑ p, (f p) ^ 2 ∧
      pauliBlock a b f 0 = f 0 ∧
      (∑ p, pauliBlock a b f p) = ∑ p, f p := by
    intro a b hne f
    have h0cn : diagCnotPullback a b f 0 = f 0 := by
      rw [diagCnotPullback_apply]
      have h0 : Function.update (Function.update (0 : Fin n → Fin 4) a
          (cnotPerm ((0 : Fin n → Fin 4) a, (0 : Fin n → Fin 4) b)).1) b
          (cnotPerm ((0 : Fin n → Fin 4) a, (0 : Fin n → Fin 4) b)).2 = 0 := by
        funext i; by_cases hib : i = b
        · subst hib; simp
        · by_cases hia : i = a
          · subst hia; simp [hib]
          · simp [hib]
      rw [h0]
    have h0avg : ∀ (ax : RotAxis) (g : (Fin n → Fin 4) → ℝ), diagAvgRot ax b g 0 = g 0 := by
      intro ax g; rw [diagAvgRot_apply]; simp
    have hsum_avg : ∀ (ax : RotAxis) (g : (Fin n → Fin 4) → ℝ),
        (∑ p, diagAvgRot ax b g p) = ∑ p, g p := by
      intro ax g
      have h := diagAvgRot_selfAdjoint ax b g (fun _ => 1)
      have h1 : diagAvgRot ax b (fun _ => (1 : ℝ)) = fun _ => 1 := by
        funext p; rw [diagAvgRot_apply]; split_ifs <;> ring
      simpa [pauliDot, h1] using h
    have hsum_cn : (∑ p, diagCnotPullback a b f p) = ∑ p, f p := by
      have h := diagCnotPullback_selfAdjoint a b hne f (fun _ => 1)
      simpa [pauliDot, diagCnotPullback_apply] using h
    refine ⟨?_, ?_, ?_⟩
    · unfold pauliBlock
      exact (diagAvgRot_normSq_le _ _ _).trans
        ((diagAvgRot_normSq_le _ _ _).trans
          ((diagAvgRot_normSq_le _ _ _).trans (diagCnotPullback_normSq a b hne f).le))
    · unfold pauliBlock; rw [h0avg, h0avg, h0avg, h0cn]
    · unfold pauliBlock; rw [hsum_avg, hsum_avg, hsum_avg, hsum_cn]
  have hstep : ∀ (r : ℕ) (hr : r ≤ n),
      (∑ p, (pauliLayerAux n hn r hr w p) ^ 2) ≤ ∑ p, (w p) ^ 2 ∧
      pauliLayerAux n hn r hr w 0 = w 0 ∧
      (∑ p, pauliLayerAux n hn r hr w p) = ∑ p, w p := by
    intro r hr
    induction r with
    | zero => exact ⟨le_rfl, rfl, rfl⟩
    | succ r ih =>
      rcases ih (by omega) with ⟨hle, h0, hs⟩
      let k : Fin n := ⟨r, by omega⟩
      rcases hblk k (nextIdx n hn k) (nextIdx_ne hn k) (pauliLayerAux n hn r (by omega) w) with
        ⟨h1, h2, h3⟩
      exact ⟨h1.trans hle, h2.trans h0, h3.trans hs⟩
  exact hstep n le_rfl

/-- **Strict contraction of `pauliLayerLT` on `Z`-invariant `E₁⊥`**, transferring the exact
Appendix F.1 contraction factor `r < 1` via the `2^n`-scaled isometry `pauli3ToVT`! -/
theorem pauliLayerLT_zInv_orth_contraction (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ w : (Fin n → Fin 4) → ℝ, IsZInvariant w → w 0 = 0 → (∑ p : Fin n → Fin 4, w p) = 0 →
        (∑ p : Fin n → Fin 4, (pauliLayerLT n hn w p) ^ 2) ≤
          r ^ 2 * ∑ p : Fin n → Fin 4, (w p) ^ 2 := by
  rcases (layerTransferLT_orth_contraction n hn).2 with ⟨r, hr0, hr1, hcontr⟩
  refine ⟨r, hr0, hr1, fun w hzw hw0 hws => ?_⟩
  let v : (Fin n → Fin 3) → ℂ := fun s => (pauli3ToVT w s : ℂ)
  have horth : (∑ s, star (vecV12Pow n s) * v s = 0) ∧ (∑ s, star (vecV13Pow n s) * v s = 0) := by
    have h1_z : IsZInvariant (fun _ : Fin n → Fin 4 => (1 : ℝ)) := fun _ _ _ => rfl
    have h0_z : IsZInvariant (fun p : Fin n → Fin 4 => if p = 0 then (1 : ℝ) else 0) := by
      intro p q hpq
      have hiff : p = 0 ↔ q = 0 := by
        constructor <;> intro h <;> funext i
        · have hi := hpq i; rw [h] at hi
          generalize q i = a at hi ⊢; fin_cases a <;> simp [pauli3Class] at hi ⊢
        · have hi := hpq i; rw [h] at hi
          generalize p i = a at hi ⊢; fin_cases a <;> simp [pauli3Class] at hi ⊢
      simp [hiff]
    have hstar : ∀ s, star (vecV12Pow n s) = vecV12Pow n s ∧
        star (vecV13Pow n s) = vecV13Pow n s := fun s => by
      constructor
      · rw [vecV12Pow_apply, ← Complex.ofReal_prod, Complex.star_def, Complex.conj_ofReal]
      · rw [vecV13Pow_apply, ← Complex.ofReal_prod, Complex.star_def, Complex.conj_ofReal]
    constructor
    · have hdot := pauli3ToVT_dot h1_z hzw
      have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hmul : (2 : ℂ) ^ n * (∑ s, star (vecV12Pow n s) * v s) = 0 := by
        calc (2 : ℂ) ^ n * (∑ s, star (vecV12Pow n s) * v s)
            = ∑ s, ((2 : ℂ) ^ n * vecV12Pow n s) * v s := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
                rw [(hstar s).1]; ring
          _ = (((∑ s, pauli3ToVT (fun _ => (1 : ℝ)) s * pauli3ToVT w s) : ℝ) : ℂ) := by
              simp only [Complex.ofReal_sum, Complex.ofReal_mul]
              refine Finset.sum_congr rfl fun s _ => by
                rw [(pauli3ToVT_basis_E1 n s).1]
          _ = (((2 : ℝ) ^ n * ∑ p, (1 : ℝ) * w p : ℝ) : ℂ) := by rw [hdot]
          _ = 0 := by simp [hws]
      exact (mul_eq_zero.mp hmul).resolve_left h2ne
    · have hdot := pauli3ToVT_dot h0_z hzw
      calc (∑ s, star (vecV13Pow n s) * v s)
          = (((∑ s, pauli3ToVT (fun p => if p = 0 then (1 : ℝ) else 0) s * pauli3ToVT w s) :
              ℝ) : ℂ) := by
            simp only [Complex.ofReal_sum, Complex.ofReal_mul]
            refine Finset.sum_congr rfl fun s _ => by
              rw [(hstar s).2, ← (pauli3ToVT_basis_E1 n s).2]
        _ = (((2 : ℝ) ^ n * ∑ p, (if p = 0 then (1 : ℝ) else 0) * w p : ℝ) : ℂ) := by rw [hdot]
        _ = 0 := by simp [hw0]
  have hbd := hcontr v horth
  have hnorm_v : (∑ s, Complex.normSq (v s)) = (2 : ℝ) ^ n * ∑ p, (w p) ^ 2 := by
    have hdot := pauli3ToVT_dot hzw hzw
    have h1 : ∀ x : ℝ, Complex.normSq (x : ℂ) = x * x := fun x => by
      simp [Complex.normSq_ofReal]
    simp_rw [v, h1, sq]
    exact hdot
  have hnorm_lv : (∑ s, Complex.normSq (layerTransferLT n hn v s)) =
      (2 : ℝ) ^ n * ∑ p, (pauliLayerLT n hn w p) ^ 2 := by
    rw [← pauli3ToVT_pauliLayerLT n hn hzw]
    have hdot := pauli3ToVT_dot (pauliLayerLT_isZInvariant n hn w)
      (pauliLayerLT_isZInvariant n hn w)
    have h1 : ∀ x : ℝ, Complex.normSq (x : ℂ) = x * x := fun x => by
      simp [Complex.normSq_ofReal]
    simp_rw [h1, sq]
    exact hdot
  rw [hnorm_lv, hnorm_v] at hbd
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith

/-- Exponential contraction of `(pauliLayerLT n hn)^[L]` and `(pauliLayerAdj n hn)^[L]` on
`E₁_pauli⊥ = {w | w 0 = 0 ∧ ∑ p, w p = 0}` for all `L : ℕ` (with `r < 1` from Appendix F.1). -/
theorem pauliLayer_iter_orth_contraction (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      (∀ (L : ℕ) (w : (Fin n → Fin 4) → ℝ), IsZInvariant w → w 0 = 0 →
        (∑ p : Fin n → Fin 4, w p) = 0 →
        (∑ p : Fin n → Fin 4, ((pauliLayerLT n hn)^[L] w p) ^ 2) ≤
          (r ^ L) ^ 2 * ∑ p : Fin n → Fin 4, (w p) ^ 2) ∧
      (∀ (L : ℕ) (w : (Fin n → Fin 4) → ℝ), w 0 = 0 → (∑ p : Fin n → Fin 4, w p) = 0 →
        (∑ p : Fin n → Fin 4, ((pauliLayerLT n hn)^[L] w p) ^ 2) ≤
          (r ^ (L - 1)) ^ 2 * ∑ p : Fin n → Fin 4, (w p) ^ 2) ∧
      (∀ (L : ℕ) (v : (Fin n → Fin 4) → ℝ), v 0 = 0 → (∑ p : Fin n → Fin 4, v p) = 0 →
        (∑ p : Fin n → Fin 4, ((pauliLayerAdj n hn)^[L] v p) ^ 2) ≤
          (r ^ (L - 1)) ^ 2 * ∑ p : Fin n → Fin 4, (v p) ^ 2) := by
  rcases pauliLayerLT_zInv_orth_contraction n hn with ⟨r, hr0, hr1, hcontr⟩
  have hiter_zinv : ∀ (L : ℕ) (w : (Fin n → Fin 4) → ℝ), IsZInvariant w → w 0 = 0 →
      (∑ p : Fin n → Fin 4, w p) = 0 →
      IsZInvariant ((pauliLayerLT n hn)^[L] w) ∧
      ((pauliLayerLT n hn)^[L] w) 0 = 0 ∧
      (∑ p : Fin n → Fin 4, (pauliLayerLT n hn)^[L] w p) = 0 ∧
      (∑ p : Fin n → Fin 4, ((pauliLayerLT n hn)^[L] w p) ^ 2) ≤
        (r ^ L) ^ 2 * ∑ p : Fin n → Fin 4, (w p) ^ 2 := by
    intro L
    induction L with
    | zero => intro w hz h0 hs; exact ⟨hz, h0, hs, by simp⟩
    | succ L ih =>
      intro w hz h0 hs
      rcases ih w hz h0 hs with ⟨hzL, h0L, hsL, hleL⟩
      rw [Function.iterate_succ_apply']
      rcases pauliLayerLT_basic n hn ((pauliLayerLT n hn)^[L] w) with ⟨_, h0', hs'⟩
      refine ⟨pauliLayerLT_isZInvariant n hn _, h0'.trans h0L, hs'.trans hsL, ?_⟩
      calc (∑ p, (pauliLayerLT n hn ((pauliLayerLT n hn)^[L] w) p) ^ 2)
          ≤ r ^ 2 * ∑ p, ((pauliLayerLT n hn)^[L] w p) ^ 2 := hcontr _ hzL h0L hsL
        _ ≤ r ^ 2 * ((r ^ L) ^ 2 * ∑ p, (w p) ^ 2) :=
            mul_le_mul_of_nonneg_left hleL (sq_nonneg r)
        _ = (r ^ (L + 1)) ^ 2 * ∑ p, (w p) ^ 2 := by ring
  have hiter_gen : ∀ (L : ℕ) (w : (Fin n → Fin 4) → ℝ), w 0 = 0 → (∑ p : Fin n → Fin 4, w p) = 0 →
      (∑ p : Fin n → Fin 4, ((pauliLayerLT n hn)^[L] w p) ^ 2) ≤
        (r ^ (L - 1)) ^ 2 * ∑ p : Fin n → Fin 4, (w p) ^ 2 := by
    intro L w h0 hs
    cases L with
    | zero => simp
    | succ L =>
      rw [Function.iterate_succ_apply, Nat.add_sub_cancel]
      rcases pauliLayerLT_basic n hn w with ⟨hle1, h01, hs1⟩
      have hbd := (hiter_zinv L (pauliLayerLT n hn w) (pauliLayerLT_isZInvariant n hn w)
        (h01.trans h0) (hs1.trans hs)).2.2.2
      exact hbd.trans (mul_le_mul_of_nonneg_left hle1 (sq_nonneg _))
  have hadj_iter : ∀ (L : ℕ) (u v : (Fin n → Fin 4) → ℝ),
      pauliDot ((pauliLayerLT n hn)^[L] u) v = pauliDot u ((pauliLayerAdj n hn)^[L] v) := by
    intro L
    induction L with
    | zero => intro _ _; rfl
    | succ L ih =>
      intro u v
      rw [Function.iterate_succ_apply', pauliLayerLT_adjoint, ih, Function.iterate_succ_apply]
  have hadj_pres : ∀ (v : (Fin n → Fin 4) → ℝ), v 0 = 0 → (∑ p, v p) = 0 →
      pauliLayerAdj n hn v 0 = 0 ∧ (∑ p, pauliLayerAdj n hn v p) = 0 := by
    intro v h0 hs
    have h1 : pauliLayerAdj n hn v 0 = pauliDot (fun p => if p = 0 then (1 : ℝ) else 0)
        (pauliLayerAdj n hn v) := by
      unfold pauliDot; simp
    have h2 : (∑ p, pauliLayerAdj n hn v p) = pauliDot (fun _ => (1 : ℝ))
        (pauliLayerAdj n hn v) := by
      unfold pauliDot; simp
    have hfix0 : pauliLayerLT n hn (fun p => if p = 0 then (1 : ℝ) else 0) =
        fun p => if p = 0 then (1 : ℝ) else 0 := by
      have hblk0 : ∀ (a b : Fin n) (hne : a ≠ b),
          pauliBlock a b (fun p => if p = 0 then (1 : ℝ) else 0) =
            fun p => if p = 0 then (1 : ℝ) else 0 := by
        intro a b hne
        have havg0 : ∀ (ax : RotAxis),
            diagAvgRot ax b (fun p : Fin n → Fin 4 => if p = 0 then (1 : ℝ) else 0) =
              fun p => if p = 0 then (1 : ℝ) else 0 := by
          intro ax; funext p; rw [diagAvgRot_apply]
          by_cases hp0 : p = 0
          · subst hp0; simp
          · by_cases hfix : p b = 0 ∨ p b = ax.idx
            · simp only [iff_true_intro hfix, ↓reduceIte]
            · have hne0 : Function.update p b (ax.partner (p b)) ≠ 0 := by
                intro h; have hb := congrFun h b
                simp only [Function.update_self, Pi.zero_apply] at hb
                generalize p b = c at hfix hb
                cases ax <;> fin_cases c <;> simp at hfix hb
              simp only [iff_false_intro hfix, iff_false_intro hp0, iff_false_intro hne0,
                ↓reduceIte]; ring
        have hcn0 : diagCnotPullback a b (fun p : Fin n → Fin 4 => if p = 0 then (1 : ℝ) else 0) =
            fun p => if p = 0 then (1 : ℝ) else 0 := by
          funext p; rw [diagCnotPullback_apply]
          have hiff : Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
              (cnotPerm (p a, p b)).2 = 0 ↔ p = 0 := by
            constructor
            · intro h
              have ha := congrFun h a
              have hb := congrFun h b
              simp only [Function.update_of_ne hne, Function.update_self, Pi.zero_apply] at ha hb
              have hpab : p a = 0 ∧ p b = 0 :=
                (cnotPerm_eq_zero_iff (p a) (p b)).mp (Prod.ext ha hb)
              funext i
              by_cases hib : i = b
              · subst hib; exact hpab.2
              · by_cases hia : i = a
                · subst hia; exact hpab.1
                · have hi := congrFun h i
                  simpa [Function.update_of_ne hib, Function.update_of_ne hia] using hi
            · rintro rfl; funext i; by_cases hib : i = b
              · subst hib; simp
              · by_cases hia : i = a
                · subst hia; simp [hib]
                · simp [hib]
          simp [hiff]
        unfold pauliBlock; rw [hcn0, havg0, havg0, havg0]
      have hst : ∀ (t : ℕ) (ht : t ≤ n),
          pauliLayerAux n hn t ht (fun p => if p = 0 then (1 : ℝ) else 0) =
            fun p => if p = 0 then (1 : ℝ) else 0 := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          simp only [pauliLayerAux, ih (by omega)]
          exact hblk0 ⟨t, by omega⟩ (nextIdx n hn ⟨t, by omega⟩) (nextIdx_ne hn _)
      exact hst n le_rfl
    have hfix1 : pauliLayerLT n hn (fun _ => (1 : ℝ)) = fun _ => 1 := by
      have hst : ∀ (t : ℕ) (ht : t ≤ n),
          pauliLayerAux n hn t ht (fun _ => (1 : ℝ)) = fun _ => 1 := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          simp only [pauliLayerAux, ih (by omega), pauliBlock]
          funext p; simp only [diagAvgRot_apply, diagCnotPullback_apply]; split_ifs <;> ring
      exact hst n le_rfl
    rw [h1, ← pauliLayerLT_adjoint, hfix0, h2, ← pauliLayerLT_adjoint, hfix1]
    exact ⟨by simp [pauliDot, h0], by simp [pauliDot, hs]⟩
  have hadj_orth : ∀ (L : ℕ) (v : (Fin n → Fin 4) → ℝ), v 0 = 0 → (∑ p, v p) = 0 →
      ((pauliLayerAdj n hn)^[L] v) 0 = 0 ∧ (∑ p, (pauliLayerAdj n hn)^[L] v p) = 0 := by
    intro L
    induction L with
    | zero => intro v h0 hs; exact ⟨h0, hs⟩
    | succ L ih =>
      intro v h0 hs
      rw [Function.iterate_succ_apply']
      rcases ih v h0 hs with ⟨h0L, hsL⟩
      exact hadj_pres _ h0L hsL
  refine ⟨r, hr0, hr1, fun L w hz h0 hs => (hiter_zinv L w hz h0 hs).2.2.2, hiter_gen, ?_⟩
  intro L v h0 hs
  set w := (pauliLayerAdj n hn)^[L] v
  rcases hadj_orth L v h0 hs with ⟨hw0, hws⟩
  have hcs : ∀ a b : (Fin n → Fin 4) → ℝ,
      (pauliDot a b) ^ 2 ≤ (∑ p, (a p) ^ 2) * (∑ p, (b p) ^ 2) := fun a b => by
    unfold pauliDot
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hnorm_w : (∑ p, (w p) ^ 2) = pauliDot ((pauliLayerLT n hn)^[L] w) v := by
    rw [hadj_iter]
    unfold pauliDot; refine Finset.sum_congr rfl fun _ _ => sq _
  have hsq : (∑ p, (w p) ^ 2) ^ 2 ≤
      (∑ p, ((pauliLayerLT n hn)^[L] w p) ^ 2) * (∑ p, (v p) ^ 2) := by
    rw [hnorm_w]; exact hcs _ _
  have hbd_w := hiter_gen L w hw0 hws
  have hnn_v : 0 ≤ ∑ p, (v p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_w : 0 ≤ ∑ p, (w p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod_le : (∑ p, (w p) ^ 2) ^ 2 ≤
      ((r ^ (L - 1)) ^ 2 * ∑ p, (v p) ^ 2) * (∑ p, (w p) ^ 2) := by
    calc (∑ p, (w p) ^ 2) ^ 2
        ≤ (∑ p, ((pauliLayerLT n hn)^[L] w p) ^ 2) * (∑ p, (v p) ^ 2) := hsq
      _ ≤ ((r ^ (L - 1)) ^ 2 * ∑ p, (w p) ^ 2) * (∑ p, (v p) ^ 2) :=
          mul_le_mul_of_nonneg_right hbd_w hnn_v
      _ = ((r ^ (L - 1)) ^ 2 * ∑ p, (v p) ^ 2) * (∑ p, (w p) ^ 2) := by ring
  by_cases hw_zero : (∑ p, (w p) ^ 2) = 0
  · rw [hw_zero]; positivity
  · have hw_pos : 0 < ∑ p, (w p) ^ 2 := lt_of_le_of_ne hnn_w (Ne.symm hw_zero)
    nlinarith

end Papers.arxiv_2102_01828
