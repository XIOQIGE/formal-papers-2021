module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09733.FullFQMSecurity
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Degenerate Joint Non-Vacuity Witnesses

Constructs concrete, non-degenerate, non-subsingleton witnesses inhabiting all parameter families,
goodness predicates, cryptographic primitives, and quantum adversaries appearing in the headline
theorems of `Papers.arxiv_2110_09733`:

* `concreteSimpleParams : SimpleParams` (`N = 4λ + 8`, `C = 1`, `t = 8(λ + 1)`, `m = 64(λ + 1)`).
* `concreteGoodMSK : SimpleMSK 2 8 4` satisfying `IsGood 1 concreteGoodMSK`, witnessing
  `lemma_f_V` and `lemma_f_W` on explicit vectors outside `A` and `A⊥`.
* `concreteSimpleCounterfeitAdv` and `concreteSimpleSabotageAdv` (`u = 2`, `T = 1`, `W₀ = Bool`)
  witnessing `simpleFQM_correct`, `thm_simple_security`, `thm_simple_security_sabotage`,
  `lemma_hybrid_indist`, `lemma_h2_h3`, `lemma_good_overwhelming`, and `thm_dist_adv`.
* `concreteSymEnc` (randomized table-based symmetric encryption with `2^(λ+1)` nonces) with an
  unconditional CPA bound `concreteSymEnc_cpaAdvantage_le` and `concreteSymEnc_cpa_negligible`
  for every `CPAAdversary`.
* `concreteSig` (`Fin (λ + 2)` key/signature spaces), `concreteFullCounterfeitAdv`, and
  `concreteFullSabotageAdv` jointly witnessing `fullFQM_correct`, `fullFQM_secure_counterfeiting`,
  `fullFQM_secure_sabotage`, and `lemma_h3_h4` unconditionally on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Concrete `SimpleParams` and `IsGood` witnesses -/

/-- Concrete non-degenerate parameter family with `N(λ) = 4λ + 8`, `C(λ) = 1`,
`t(λ) = 8(λ + 1)`, and `m(λ) = 64(λ + 1)` (`n(λ) = 128(λ + 1)`). -/
def concreteSimpleParams : SimpleParams where
  N lam := 4 * lam + 8
  C _ := 1
  m lam := 64 * (lam + 1)
  t lam := 8 * (lam + 1)
  N_poly := Cslib.PolynomiallyBounded.add
    (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 4)
      Cslib.PolynomiallyBounded.id)
    (Cslib.PolynomiallyBounded.const 8)
  C_lt_N lam := by omega
  m_pos lam := by omega
  hCt lam := by omega
  ht lam := by omega
  ht_ge lam := by omega
  m_poly := Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 64)
    (Cslib.PolynomiallyBounded.add Cslib.PolynomiallyBounded.id (Cslib.PolynomiallyBounded.const 1))

private lemma mem_orthComplement_stdCoordSubspace {m : ℕ} (x : Vec (2 * m)) :
    x ∈ orthComplement (stdCoordSubspace (2 * m) m) ↔ ∀ i : Fin (2 * m), i.1 < m → x i = 0 := by
  rw [mem_orthComplement_iff]
  constructor
  · intro hx i hi
    have hbasis : (Pi.single i (1 : ZMod 2) : Vec (2 * m)) ∈ stdCoordSubspace (2 * m) m := by
      rw [mem_stdCoordSubspace_iff]
      intro j hj
      have hne : j ≠ i := fun h => by subst h; omega
      simp [Pi.single_eq_of_ne hne]
    have hdot := hx _ hbasis
    simpa [dotProduct, Pi.single_apply] using hdot
  · intro hx y hy
    rw [mem_stdCoordSubspace_iff] at hy
    change ∑ i : Fin (2 * m), x i * y i = 0
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i.1 < m
    · rw [hx i hi, zero_mul]
    · rw [hy i (by omega), mul_zero]

private lemma stdCoordSubspace_inf_orthComplement_eq_bot (m : ℕ) :
    stdCoordSubspace (2 * m) m ⊓ orthComplement (stdCoordSubspace (2 * m) m) = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot, mem_stdCoordSubspace_iff,
    mem_orthComplement_stdCoordSubspace]
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    by_cases hi : i.1 < m
    · exact h2 i hi
    · exact h1 i (by omega)
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Concrete non-degenerate `SimpleMSK 2 8 4` (`N = 2`, `C = 1`, `n = 8`, `m = 4`, `t = 4`)
with `A = stdCoordSubspace 8 4`, `A ⊓ A⊥ = ⊥`, honest user `0` holding `(e_0, e_4)`, and corrupted
user `1` holding `(e_1, e_5)`. -/
def concreteGoodMSK : SimpleMSK 2 8 4 where
  A := stdCoordSubspace 8 4
  hA := finrank_stdCoordSubspace (by omega)
  v i := Pi.single ⟨i.1, by omega⟩ (1 : ZMod 2)
  hv i := by
    rw [mem_stdCoordSubspace_iff]
    intro j hj
    have hne : j ≠ ⟨i.1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [Pi.single_eq_of_ne hne]
  w j := Pi.single ⟨4 + j.1, by omega⟩ (1 : ZMod 2)
  hw j := by
    have hmem : (Pi.single ⟨4 + j.1, by omega⟩ (1 : ZMod 2) : Vec (2 * 4)) ∈
        orthComplement (stdCoordSubspace (2 * 4) 4) := by
      rw [mem_orthComplement_stdCoordSubspace]
      intro i hi
      have hne : i ≠ ⟨4 + j.1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne]
    exact hmem
  I id _ := if id.1 = 0 then 0 else 1
  J id _ := if id.1 = 0 then 0 else 1

/-- `concreteGoodMSK` unconditionally satisfies the repaired goodness predicate `IsGood 1`. -/
theorem concreteGoodMSK_isGood : IsGood 1 concreteGoodMSK := by
  refine IsGood.intro ?_ ?_
  · rw [isGoodLiteral_iff]
    intro id hid
    have hid0 : id = 0 := Fin.ext (by omega)
    subst hid0
    constructor
    · have hlt : advSubspaceV 1 concreteGoodMSK <
          advSubspaceV 1 concreteGoodMSK ⊔ userSubspaceV concreteGoodMSK 0 := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        have hmem0 : (Pi.single (0 : Fin 8) (1 : ZMod 2) : Vec 8) ∈
            userSubspaceV concreteGoodMSK 0 := by
          rw [userSubspaceV_eq]
          refine Submodule.subset_span ?_
          refine ⟨(0 : Fin 4), ?_, rfl⟩
          rw [Finset.mem_coe, mem_image]
          exact ⟨0, mem_univ _, by simp [concreteGoodMSK]⟩
        have hmemAdv : (Pi.single (0 : Fin 8) (1 : ZMod 2) : Vec 8) ∈
            advSubspaceV 1 concreteGoodMSK := by
          rw [heq]; exact Submodule.mem_sup_right hmem0
        have hcoord0 : ∀ y ∈ advSubspaceV 1 concreteGoodMSK, y (0 : Fin 8) = 0 := by
          intro y hy
          rw [advSubspaceV_eq] at hy
          refine Submodule.span_induction (p := fun y _ => y (0 : Fin 8) = 0) ?_ rfl
            (fun a b _ _ ha hb => by change a 0 + b 0 = 0; rw [ha, hb, add_zero])
            (fun c a _ ha => by change c * a 0 = 0; rw [ha, mul_zero]) hy
          rintro x ⟨i, hi, rfl⟩
          rw [Finset.mem_coe, mem_biUnion] at hi
          rcases hi with ⟨u, hu, hi'⟩
          have hu0 : u ≠ 0 := fun h => by
            have := (mem_filter.mp hu).2; subst h; simp at this
          rw [mem_image] at hi'
          rcases hi' with ⟨l, _, rfl⟩
          simp [concreteGoodMSK, hu0]
        have h10 := hcoord0 _ hmemAdv
        simp at h10
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    · have hlt : advSubspaceW 1 concreteGoodMSK <
          advSubspaceW 1 concreteGoodMSK ⊔ userSubspaceW concreteGoodMSK 0 := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        have hmem0 : (Pi.single (4 : Fin 8) (1 : ZMod 2) : Vec 8) ∈
            userSubspaceW concreteGoodMSK 0 := by
          rw [userSubspaceW_eq]
          refine Submodule.subset_span ?_
          refine ⟨(0 : Fin 4), ?_, rfl⟩
          rw [Finset.mem_coe, mem_image]
          exact ⟨0, mem_univ _, by simp [concreteGoodMSK]⟩
        have hmemAdv : (Pi.single (4 : Fin 8) (1 : ZMod 2) : Vec 8) ∈
            advSubspaceW 1 concreteGoodMSK := by
          rw [heq]; exact Submodule.mem_sup_right hmem0
        have hcoord4 : ∀ y ∈ advSubspaceW 1 concreteGoodMSK, y (4 : Fin 8) = 0 := by
          intro y hy
          rw [advSubspaceW_eq] at hy
          refine Submodule.span_induction (p := fun y _ => y (4 : Fin 8) = 0) ?_ rfl
            (fun a b _ _ ha hb => by change a 4 + b 4 = 0; rw [ha, hb, add_zero])
            (fun c a _ ha => by change c * a 4 = 0; rw [ha, mul_zero]) hy
          rintro x ⟨j, hj, rfl⟩
          rw [Finset.mem_coe, mem_biUnion] at hj
          rcases hj with ⟨u, hu, hj'⟩
          have hu0 : u ≠ 0 := fun h => by
            have := (mem_filter.mp hu).2; subst h; simp at this
          rw [mem_image] at hj'
          rcases hj' with ⟨l, _, rfl⟩
          simp only [concreteGoodMSK, Fin.val_eq_zero_iff, hu0, ↓reduceIte, Fin.val_one]
          exact Pi.single_eq_of_ne (by decide) _
        have h10 := hcoord4 _ hmemAdv
        simp at h10
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  · have hbot : concreteGoodMSK.A ⊓ orthComplement concreteGoodMSK.A = ⊥ :=
      stdCoordSubspace_inf_orthComplement_eq_bot 4
    rw [hbot, finrank_bot]
    omega

/-- Joint non-vacuity witness for `lemma_f_V` and `lemma_f_W` on `concreteGoodMSK` and explicit
non-member vectors `e_4 ∉ A` and `e_0 ∉ A⊥`. -/
theorem witness_lemma_f :
    ((uniformStabilizerPMF concreteGoodMSK.A).toOuterMeasure
        {M | (Pi.single (4 : Fin 8) (1 : ZMod 2) : Vec 8) ∈
          orthComplement (userSubspaceW (applyMatrix 1 concreteGoodMSK M) 0)}).toReal ≤
      2 * (2 : ℝ)⁻¹ ^ (4 / 8) ∧
    ((uniformStabilizerPMF concreteGoodMSK.A).toOuterMeasure
        {M | (Pi.single (0 : Fin 8) (1 : ZMod 2) : Vec 8) ∈
          orthComplement (userSubspaceV (applyMatrix 1 concreteGoodMSK M) 0)}).toReal ≤
      2 * (2 : ℝ)⁻¹ ^ (4 / 8) := by
  have hx4 : (Pi.single (4 : Fin 8) (1 : ZMod 2) : Vec 8) ∉ concreteGoodMSK.A := by
    intro h
    change (Pi.single (4 : Fin 8) (1 : ZMod 2) : Vec 8) ∈ stdCoordSubspace 8 4 at h
    rw [mem_stdCoordSubspace_iff] at h
    have h0 := h (4 : Fin 8) (by decide)
    simp at h0
  have hx0 : (Pi.single (0 : Fin 8) (1 : ZMod 2) : Vec 8) ∉ orthComplement concreteGoodMSK.A := by
    intro h
    change (Pi.single (0 : Fin 8) (1 : ZMod 2) : Vec (2 * 4)) ∈
      orthComplement (stdCoordSubspace (2 * 4) 4) at h
    rw [mem_orthComplement_stdCoordSubspace] at h
    have h0 := h (0 : Fin 8) (by decide)
    simp at h0
  exact ⟨lemma_f_W (m := 4) concreteGoodMSK_isGood (id := (0 : Fin 2)) (by decide) hx4,
    lemma_f_V (m := 4) concreteGoodMSK_isGood (id := (0 : Fin 2)) (by decide) hx0⟩

/-! ### Concrete Simple FQM witnesses (`simpleFQM_correct`, `thm_simple_security`, sabotage) -/

/-- Non-degenerate Simple FQM counterfeiting adversary (`u = 2`, `T = 1`, `W₀ = Bool`) targeting
two distinct honest verifiers (`0` and `1`). -/
noncomputable def concreteSimpleCounterfeitAdv :
    SimpleCounterfeitAdv concreteSimpleParams where
  u _ := 2
  T _ := 1
  u_poly := Cslib.PolynomiallyBounded.const 2
  T_poly := Cslib.PolynomiallyBounded.const 1
  W₀ _ := Bool
  U _ _ _ := LinearIsometry.id
  E lam _ := dummySimpleEmbedIso (concreteSimpleParams.C_lt_N lam) false
  ids lam _ k := ⟨k.1, by have := k.isLt; simp [concreteSimpleParams]; omega⟩

/-- Non-degenerate Simple FQM sabotage adversary (`T = 1`, `W₀ = Bool`) targeting two distinct
honest verifiers (`id₁ = 0`, `id₂ = 1`). -/
noncomputable def concreteSimpleSabotageAdv :
    SimpleSabotageAdv concreteSimpleParams where
  T _ := 1
  T_poly := Cslib.PolynomiallyBounded.const 1
  W₀ _ := Bool
  U _ _ _ := LinearIsometry.id
  E lam _ :=
    let q₀ : DistQuery (concreteSimpleParams.N lam) (concreteSimpleParams.C lam)
        (2 * concreteSimpleParams.m lam) :=
      (⟨0, by simp [concreteSimpleParams]⟩, false, 0)
    { toFun := fun ψ => WithLp.toLp 2 fun p =>
        if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2 = false then ψ.ofLp p.2.2.1 else 0
      map_add' := fun _ _ => by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
      norm_map' := fun ψ => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        let e : (DistQuery (concreteSimpleParams.N lam) (concreteSimpleParams.C lam)
              (2 * concreteSimpleParams.m lam) × Bool ×
              Vec (2 * concreteSimpleParams.m lam) × Bool) ≃
            (Vec (2 * concreteSimpleParams.m lam) ×
              (DistQuery (concreteSimpleParams.N lam) (concreteSimpleParams.C lam)
                (2 * concreteSimpleParams.m lam) × Bool × Bool)) :=
          { toFun := fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2)
            invFun := fun q => (q.2.1, q.2.2.1, q.1, q.2.2.2)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
        rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (q₀, false, false)
          (fun a _ hne => by
            have hnot : ¬ (a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2 = false) := by
              rintro ⟨h1, h2, h3⟩; exact hne (Prod.ext h1 (Prod.ext h2 h3))
            change ‖if a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2 = false then _ else 0‖ ^ 2 = 0
            split_ifs; simp)
          (fun h => absurd (mem_univ _) h)]
        change ‖if q₀ = q₀ ∧ false = false ∧ false = false then ψ.ofLp x else 0‖ ^ 2 = _
        simp }
  id₁ _ _ := ⟨0, by simp [concreteSimpleParams]⟩
  id₂ _ _ := ⟨1, by simp [concreteSimpleParams]⟩

/-- Joint non-vacuity witness for Simple FQM correctness, counterfeiting security, sabotage
security, hybrid indistinguishability, `lemma_good_overwhelming`, and `thm_dist_adv`. -/
theorem witness_simpleFQM :
    (simpleFQM concreteSimpleParams).IsCorrect ∧
    Negligible (fun lam => Real.toNNReal (simpleH0ExpectedWin concreteSimpleCounterfeitAdv lam)) ∧
    Negligible (fun lam => Real.toNNReal (simpleSabH0ExpectedWin concreteSimpleSabotageAdv lam)) ∧
    Negligible (fun lam =>
      Real.toNNReal (((simpleSetupPMF (concreteSimpleParams.N lam)
        (2 * concreteSimpleParams.m lam) (concreteSimpleParams.t lam)
        (by have := concreteSimpleParams.m_pos lam; omega)).toOuterMeasure
        {msk | ¬ IsGood (concreteSimpleParams.C lam) msk}).toReal)) :=
  ⟨simpleFQM_correct concreteSimpleParams,
   thm_simple_security concreteSimpleCounterfeitAdv,
   thm_simple_security_sabotage concreteSimpleSabotageAdv,
   lemma_good_overwhelming concreteSimpleParams⟩

/-! ### Unconditionally CPA-secure randomized symmetric encryption (`concreteSymEnc`) -/

/-- Randomized table-based symmetric encryption scheme over `Vec (2 * P.m lam)` with
`2^(λ + 1)` nonces: `k : Fin (2^(λ+1)) → Vec (2m)` is a uniformly random one-time pad table,
`Enc(k, msg)` samples a fresh nonce `r` and outputs `(r, k r + msg)`, and
`Dec(k, (r, c)) = c + k r`. Information-theoretically CPA-secure against every polynomial-query
`CPAAdversary`. -/
noncomputable def concreteSymEnc (P : SimpleParams) :
    SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)) where
  Key lam := Fin (2 ^ (lam + 1)) → Vec (2 * P.m lam)
  CT lam := Fin (2 ^ (lam + 1)) × Vec (2 * P.m lam)
  keygen lam := uniformOfFintype (Fin (2 ^ (lam + 1)) → Vec (2 * P.m lam))
  enc lam k msg := (uniformOfFintype (Fin (2 ^ (lam + 1)))).map fun r => (r, k r + msg)
  dec _ k ct := ct.2 + k ct.1
  correct lam k msg ct _ hct := by
    rw [PMF.mem_support_map_iff] at hct
    rcases hct with ⟨r, _, rfl⟩
    funext i
    change (k r i + msg i) + k r i = msg i
    have h2 : k r i + k r i = (0 : ZMod 2) := by
      have : (2 : ZMod 2) = 0 := by decide
      rw [← two_mul, this, zero_mul]
    calc (k r i + msg i) + k r i = (k r i + k r i) + msg i := by ring
      _ = msg i := by rw [h2, zero_add]

private theorem vec_add_cancel_self {n : ℕ} (u v : Vec n) : (u + v) + u = v := by
  funext i
  have h2 : u i + u i = (0 : ZMod 2) := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, this, zero_mul]
  change (u i + v i) + u i = v i
  calc (u i + v i) + u i = (u i + u i) + v i := by ring
    _ = v i := by rw [h2, zero_add]

private theorem abs_bind_game_sub_le {α : Type*} (p : PMF α) (f g : α → Game) {B : ℝ}
    (hB : 0 ≤ B) (hfg : ∀ a, |(f a true).toReal - (g a true).toReal| ≤ B) :
    |((p.bind f) true).toReal - ((p.bind g) true).toReal| ≤ B := by
  have hle1 : (p.bind f) true ≤ (p.bind g) true + ENNReal.ofReal B := by
    rw [PMF.bind_apply, PMF.bind_apply]
    have hpt : ∀ a, p a * f a true ≤ p a * g a true + p a * ENNReal.ofReal B := fun a => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have h1 : (f a true).toReal ≤ (g a true).toReal + B := by linarith [(abs_le.mp (hfg a)).2]
      have hle_ofReal : ENNReal.ofReal (f a true).toReal ≤
          ENNReal.ofReal ((g a true).toReal + B) := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ENNReal.ofReal_add ENNReal.toReal_nonneg hB,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at hle_ofReal
      exact hle_ofReal
    calc ∑' a, p a * f a true
        ≤ ∑' a, (p a * g a true + p a * ENNReal.ofReal B) :=
          tsum_le_tsum hpt
      _ = (∑' a, p a * g a true) + ∑' a, p a * ENNReal.ofReal B :=
          tsum_add
      _ = (∑' a, p a * g a true) + ENNReal.ofReal B := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hle2 : (p.bind g) true ≤ (p.bind f) true + ENNReal.ofReal B := by
    rw [PMF.bind_apply, PMF.bind_apply]
    have hpt : ∀ a, p a * g a true ≤ p a * f a true + p a * ENNReal.ofReal B := fun a => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have h1 : (g a true).toReal ≤ (f a true).toReal + B := by linarith [(abs_le.mp (hfg a)).1]
      have hle_ofReal : ENNReal.ofReal (g a true).toReal ≤
          ENNReal.ofReal ((f a true).toReal + B) := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ENNReal.ofReal_add ENNReal.toReal_nonneg hB,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at hle_ofReal
      exact hle_ofReal
    calc ∑' a, p a * g a true
        ≤ ∑' a, (p a * f a true + p a * ENNReal.ofReal B) :=
          tsum_le_tsum hpt
      _ = (∑' a, p a * f a true) + ∑' a, p a * ENNReal.ofReal B :=
          tsum_add
      _ = (∑' a, p a * f a true) + ENNReal.ofReal B := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have htr1 : ((p.bind f) true).toReal ≤ ((p.bind g) true).toReal + B := by
    have := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) hle1
    rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB] at this
  have htr2 : ((p.bind g) true).toReal ≤ ((p.bind f) true).toReal + B := by
    have := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) hle2
    rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB] at this
  rw [abs_le]; constructor <;> linarith

private theorem pi_map_uniformOfFintype {q : ℕ} {α β : Type*} [Fintype α] [Nonempty α] [Finite β]
    (f : Fin q → α → β) :
    (Cslib.Probability.PMF.pi fun r : Fin q => (uniformOfFintype α).map (f r)) =
      (uniformOfFintype (Fin q → α)).map (fun a r => f r (a r)) := by
  classical
  ext y
  rw [Cslib.Probability.PMF.pi_apply, PMF.map_apply]
  have hpt : ∀ r : Fin q,
      ((uniformOfFintype α).map (f r)) (y r) =
        ∑ a : α, if y r = f r a then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := fun r => by
    rw [PMF.map_apply, tsum_fintype]
    refine sum_congr rfl fun a _ => by split_ifs <;> simp [uniformOfFintype_apply]
  simp_rw [hpt]
  rw [Fintype.prod_sum, tsum_fintype]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : y = fun r => f r (a r)
  · subst h
    simp only [↓reduceIte, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ENNReal.inv_pow, Finset.prod_const, card_univ]
  · simp only [h, ↓reduceIte]
    have hex : ∃ r : Fin q, y r ≠ f r (a r) := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (mem_univ r) (by simp [hr])

/-- Unconditional information-theoretic CPA advantage bound for `concreteSymEnc P`: every
`q(λ)`-query CPA adversary has advantage at most `q(λ) / 2^(λ + 1)`. -/
theorem concreteSymEnc_cpaAdvantage_le (P : SimpleParams)
    (D : CPAAdversary (concreteSymEnc P)) (lam : ℕ) :
    (cpaAdvantage (concreteSymEnc P) D lam : ℝ) ≤ (D.q lam : ℝ) / (2 : ℝ) ^ (lam + 1) := by
  rw [cpaAdvantage_eq, coe_succProbability, coe_succProbability]
  set Nonce := Fin (2 ^ (lam + 1))
  set Key := Nonce → Vec (2 * P.m lam)
  have hgame : ∀ b : Bool,
      cpaGame (concreteSymEnc P) D b lam =
        (D.choose lam).bind fun ⟨st, auxMsgs, m₀, m₁⟩ =>
          (uniformOfFintype (Fin (D.q lam) → Nonce)).bind fun auxR =>
            (uniformOfFintype Nonce).bind fun rStar =>
              (uniformOfFintype Key).bind fun k =>
                D.dist lam st
                  (fun r => (auxR r, k (auxR r) + auxMsgs r))
                  (rStar, k rStar + if b = false then m₀ else m₁) := fun b => by
    rw [cpaGame_eq, PMF.bind_comm]
    congr 1; funext ⟨st, auxMsgs, m₀, m₁⟩
    have hcomm : ∀ k : Key,
        ((Cslib.Probability.PMF.pi fun r : Fin (D.q lam) =>
            (concreteSymEnc P).enc lam k (auxMsgs r)).bind fun auxCTs =>
          ((concreteSymEnc P).enc lam k (if b = false then m₀ else m₁)).bind fun cStar =>
            D.dist lam st auxCTs cStar) =
        (uniformOfFintype (Fin (D.q lam) → Nonce)).bind fun auxR =>
          (uniformOfFintype Nonce).bind fun rStar =>
            D.dist lam st (fun r => (auxR r, k (auxR r) + auxMsgs r))
              (rStar, k rStar + if b = false then m₀ else m₁) := fun k => by
      let fEnc : Fin (D.q lam) → Nonce → (concreteSymEnc P).CT lam :=
        fun r nr => (nr, k nr + auxMsgs r)
      let gEnc : Nonce → (concreteSymEnc P).CT lam :=
        fun rStar => (rStar, k rStar + if b = false then m₀ else m₁)
      have h1 : (Cslib.Probability.PMF.pi fun r : Fin (D.q lam) =>
          (concreteSymEnc P).enc lam k (auxMsgs r)) =
          (uniformOfFintype (Fin (D.q lam) → Nonce)).map (fun a r => fEnc r (a r)) :=
        pi_map_uniformOfFintype fEnc
      have h2 : (concreteSymEnc P).enc lam k (if b = false then m₀ else m₁) =
          (uniformOfFintype Nonce).map gEnc := rfl
      rw [h1, h2, PMF.bind_map]
      congr 1; funext auxR
      dsimp only [Function.comp_apply]
      rw [PMF.bind_map]
      rfl
    change (uniformOfFintype Key).bind (fun k =>
        (Cslib.Probability.PMF.pi fun r : Fin (D.q lam) =>
          (concreteSymEnc P).enc lam k (auxMsgs r)).bind fun auxCTs =>
        ((concreteSymEnc P).enc lam k (if b = false then m₀ else m₁)).bind fun cStar =>
          D.dist lam st auxCTs cStar) = _
    simp_rw [hcomm]
    rw [PMF.bind_comm]
    congr 1; funext auxR
    rw [PMF.bind_comm]
  rw [hgame false, hgame true]
  refine abs_bind_game_sub_le (D.choose lam) _ _ (by positivity) fun ⟨st, auxMsgs, m₀, m₁⟩ => ?_
  -- Fixed `(st, auxMsgs, m₀, m₁)`: expand outer sums over `auxR` and `rStar`.
  let G : Bool → (Fin (D.q lam) → Nonce) → Nonce → Game := fun b auxR rStar =>
    (uniformOfFintype Key).bind fun k =>
      D.dist lam st (fun r => (auxR r, k (auxR r) + auxMsgs r))
        (rStar, k rStar + if b = false then m₀ else m₁)
  have hG_eq_of_nocoll : ∀ (auxR : Fin (D.q lam) → Nonce) (rStar : Nonce),
      (∀ r, auxR r ≠ rStar) → G false auxR rStar = G true auxR rStar := by
    intro auxR rStar hne
    let φ : Key ≃ Key :=
      { toFun := fun k => Function.update k rStar (k rStar + (m₀ + m₁))
        invFun := fun k => Function.update k rStar (k rStar + (m₀ + m₁))
        left_inv := fun k => by
          funext r
          by_cases hr : r = rStar
          · subst hr; simp only [Function.update_self]
            rw [add_comm (k r), vec_add_cancel_self]
          · simp [hr]
        right_inv := fun k => by
          funext r
          by_cases hr : r = rStar
          · subst hr; simp only [Function.update_self]
            rw [add_comm (k r), vec_add_cancel_self]
          · simp [hr] }
    ext out
    dsimp only [G]
    rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
    refine Fintype.sum_equiv φ _ _ fun k => ?_
    simp only [uniformOfFintype_apply, ↓reduceIte, Bool.true_eq_false]
    congr 1
    have haux : (fun r => (auxR r, φ k (auxR r) + auxMsgs r)) =
        (fun r => (auxR r, k (auxR r) + auxMsgs r)) := by
      funext r
      congr 1
      change Function.update k rStar (k rStar + (m₀ + m₁)) (auxR r) + auxMsgs r =
        k (auxR r) + auxMsgs r
      rw [Function.update_of_ne (hne r)]
    have hstar : φ k rStar + m₁ = k rStar + m₀ := by
      change Function.update k rStar (k rStar + (m₀ + m₁)) rStar + m₁ = k rStar + m₀
      rw [Function.update_self]
      funext i
      change (k rStar i + (m₀ i + m₁ i)) + m₁ i = k rStar i + m₀ i
      have h2 : m₁ i + m₁ i = (0 : ZMod 2) := by
        have : (2 : ZMod 2) = 0 := by decide
        rw [← two_mul, this, zero_mul]
      calc (k rStar i + (m₀ i + m₁ i)) + m₁ i = k rStar i + m₀ i + (m₁ i + m₁ i) := by ring
        _ = k rStar i + m₀ i := by rw [h2, add_zero]
    rw [haux, hstar]
  have hval : ∀ b : Bool,
      ((((uniformOfFintype (Fin (D.q lam) → Nonce)).bind fun auxR =>
          (uniformOfFintype Nonce).bind fun rStar => G b auxR rStar) true).toReal) =
        ((Fintype.card (Fin (D.q lam) → Nonce) : ℝ) * (Fintype.card Nonce : ℝ))⁻¹ *
          ∑ auxR : Fin (D.q lam) → Nonce,
            ∑ rStar : Nonce, (G b auxR rStar true).toReal := fun b => by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    have hinner : ∀ auxR : Fin (D.q lam) → Nonce,
        ((uniformOfFintype (Fin (D.q lam) → Nonce) auxR) *
          ((uniformOfFintype Nonce).bind (G b auxR) true)).toReal =
        ((Fintype.card (Fin (D.q lam) → Nonce) : ℝ) * (Fintype.card Nonce : ℝ))⁻¹ *
          ∑ rStar : Nonce, (G b auxR rStar true).toReal := fun auxR => by
      rw [ENNReal.toReal_mul, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      have hterm : ∀ rStar : Nonce,
          (uniformOfFintype Nonce rStar * G b auxR rStar true).toReal =
            (Fintype.card Nonce : ℝ)⁻¹ * (G b auxR rStar true).toReal := fun rStar => by
        rw [ENNReal.toReal_mul, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [hterm, ← mul_sum, ← mul_assoc, mul_inv]
    simp_rw [hinner, ← mul_sum]
  rw [hval false, hval true, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity), ← sum_sub_distrib]
  have hsum_abs : |∑ auxR : Fin (D.q lam) → Nonce,
        ((∑ rStar : Nonce, (G false auxR rStar true).toReal) -
          (∑ rStar : Nonce, (G true auxR rStar true).toReal))| ≤
      ∑ auxR : Fin (D.q lam) → Nonce, (D.q lam : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun auxR _ => ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ rStar : Nonce, |(G false auxR rStar true).toReal - (G true auxR rStar true).toReal|
        ≤ ∑ rStar : Nonce, if rStar ∈ Finset.univ.image auxR then (1 : ℝ) else 0 := by
          refine sum_le_sum fun rStar _ => ?_
          by_cases hc : rStar ∈ Finset.univ.image auxR
          · simp only [hc, ↓reduceIte]
            have h01 : ∀ b, 0 ≤ (G b auxR rStar true).toReal ∧ (G b auxR rStar true).toReal ≤ 1 :=
              fun b => ⟨ENNReal.toReal_nonneg, by
                have hle : G b auxR rStar true ≤ 1 := PMF.coe_le_one _ _
                simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle⟩
            rw [abs_le]; constructor <;> linarith [(h01 false).1, (h01 false).2, (h01 true).1,
              (h01 true).2]
          · simp only [hc, ↓reduceIte]
            have hne : ∀ r, auxR r ≠ rStar := fun r h => hc (mem_image.mpr ⟨r, mem_univ r, h⟩)
            rw [hG_eq_of_nocoll auxR rStar hne, sub_self, abs_zero]
      _ = (#(Finset.univ.image auxR) : ℝ) := by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun rStar : Nonce => rStar ∈ Finset.univ.image auxR) =
              Finset.univ.image auxR := by ext x; simp
          rw [hfilt, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (D.q lam : ℝ) := by
          have hc : #(Finset.univ.image auxR) ≤ D.q lam := by
            calc #(Finset.univ.image auxR) ≤ #(Finset.univ : Finset (Fin (D.q lam))) :=
                  Finset.card_image_le
              _ = D.q lam := by simp
          exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_left hsum_abs (by positivity)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hcardN : (Fintype.card Nonce : ℝ) = (2 : ℝ) ^ (lam + 1) := by
    simp [Nonce]
  have hcardF_pos : (Fintype.card (Fin (D.q lam) → Nonce) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2pos : (2 : ℝ) ^ (lam + 1) ≠ 0 := by positivity
  rw [hcardN]
  field_simp [hcardF_pos, h2pos]

/-- Every polynomial-query `CPAAdversary` has negligible CPA advantage against
`concreteSymEnc P`. -/
theorem concreteSymEnc_cpa_negligible (P : SimpleParams)
    (D : CPAAdversary (concreteSymEnc P)) :
    Negligible (cpaAdvantage (concreteSymEnc P) D) := by
  have hgeom : Negligible (fun lam : ℕ => ((2 : ℝ≥0)⁻¹) ^ lam) :=
    negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
  have hdom : Negligible (fun lam : ℕ => ((D.q lam : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ lam) :=
    hgeom.polynomiallyBounded_mul D.q_poly
  refine negligible_of_le hdom fun lam => ?_
  rw [← NNReal.coe_le_coe]
  refine (concreteSymEnc_cpaAdvantage_le P D lam).trans ?_
  push_cast
  rw [pow_succ, inv_pow, div_eq_mul_inv, mul_inv]
  have h2 : ((2 : ℝ) ^ lam)⁻¹ * (2 : ℝ)⁻¹ ≤ ((2 : ℝ) ^ lam)⁻¹ := by
    nlinarith [inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) lam)]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-! ### Concrete signature scheme and Full FQM joint non-vacuity witnesses -/

/-- Non-subsingleton digital signature scheme (`PK = SK = Sig = Fin (λ + 2)`). -/
noncomputable def concreteSig (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))) :
    SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam) where
  PK lam := Fin (lam + 2)
  SK lam := Fin (lam + 2)
  Sig lam := Fin (lam + 2)
  keygen lam := (uniformOfFintype (Fin (lam + 2))).map fun k => (k, k)
  sign _ sk _ := PMF.pure sk
  verify _ pk _ σ := decide (σ = pk)
  correct lam pk sk _ sig hpk hsig := by
    rw [PMF.mem_support_map_iff] at hpk
    rcases hpk with ⟨k, _, hpair⟩
    have h1 : k = pk := congrArg Prod.fst hpair
    have h2 : k = sk := congrArg Prod.snd hpair
    rw [PMF.support_pure] at hsig
    have h3 : sig = sk := Set.mem_singleton_iff.mp hsig
    subst h1; subst h3
    simp [h2]

/-- Concrete non-degenerate Full FQM counterfeiting adversary (`m_notes = 1`, `u = 2`, `T = 1`,
`W₀ = Bool`) outputting two banknote slots carrying the minted `(c_0, σ_0)` and targeting distinct
honest verifiers `0` and `1`. -/
noncomputable def concreteFullCounterfeitAdv :
    FullCounterfeitAdv concreteSimpleParams (concreteSymEnc concreteSimpleParams)
      (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams)) where
  m_notes _ := 1
  m_notes_poly := Cslib.PolynomiallyBounded.const 1
  m_notes_pos _ := by omega
  u _ := 2
  u_poly := Cslib.PolynomiallyBounded.const 2
  T _ := 1
  T_poly := Cslib.PolynomiallyBounded.const 1
  W₀ _ := Bool
  U _ _ _ := LinearIsometry.id
  E lam view :=
    let P := concreteSimpleParams
    let Enc := concreteSymEnc P
    let Sig := concreteSig P Enc
    let c₀ := (view.2 (0 : Fin 1)).1
    let σ₀ := (view.2 (0 : Fin 1)).2
    let q₀ : FullVerQuery P Enc Sig lam :=
      (⟨0, by simp [P, concreteSimpleParams]⟩, false, 0, c₀, σ₀)
    { toFun := fun ψ => WithLp.toLp 2 fun p =>
        if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2 = false ∧
            (p.2.2.1 0).2 = (c₀, σ₀) ∧ p.2.2.1 1 = (0, c₀, σ₀) then
          ψ.ofLp (fun _ => (p.2.2.1 0).1)
        else 0
      map_add' := fun _ _ => by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
      norm_map' := fun ψ => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        let e : (FullVerQuery P Enc Sig lam × Bool ×
              ((Fin 2 → FullNoteBasis P Enc Sig lam) × Bool)) ≃
            ((Fin 1 → Vec (2 * P.m lam)) ×
              (FullVerQuery P Enc Sig lam × Bool × Bool ×
                ((Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) ×
                FullNoteBasis P Enc Sig lam)) :=
          { toFun := fun p =>
              (fun _ => (p.2.2.1 0).1, p.1, p.2.1, p.2.2.2, (p.2.2.1 0).2, p.2.2.1 1)
            invFun := fun q =>
              (q.2.1, q.2.2.1,
               (![(q.1 0, q.2.2.2.2.1.1, q.2.2.2.2.1.2), q.2.2.2.2.2], q.2.2.2.1))
            left_inv := fun ⟨qf, vf, f, w⟩ => by
              refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl))
              fin_cases k <;> rfl
            right_inv := fun ⟨xs, qf, vf, w, cs0, b1⟩ => by
              refine Prod.ext (funext fun r => ?_)
                (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))))
              fin_cases r; rfl }
        rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine sum_congr rfl fun xs _ => ?_
        rw [Finset.sum_eq_single (q₀, false, false, (c₀, σ₀), (0, c₀, σ₀))
          (fun a _ hne => by
            have hnot : ¬ (a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2.1 = false ∧
                a.2.2.2.1 = (c₀, σ₀) ∧ a.2.2.2.2 = (0, c₀, σ₀)) := by
              rintro ⟨h1, h2, h3, h4, h5⟩
              exact hne (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5))))
            change ‖if a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2.1 = false ∧
                a.2.2.2.1 = (c₀, σ₀) ∧ a.2.2.2.2 = (0, c₀, σ₀) then _ else 0‖ ^ 2 = 0
            split_ifs; simp)
          (fun h => absurd (mem_univ _) h)]
        have hxs : (fun _ : Fin 1 => xs 0) = xs := funext fun r => by fin_cases r; rfl
        change ‖if q₀ = q₀ ∧ false = false ∧ false = false ∧
            (c₀, σ₀) = (c₀, σ₀) ∧ (0, c₀, σ₀) = (0, c₀, σ₀) then
          ψ.ofLp (fun _ => xs 0) else 0‖ ^ 2 = _
        simp [hxs] }
  ids _ _ k := ⟨k.1, by have := k.isLt; simp [concreteSimpleParams]; omega⟩

/-- Concrete non-degenerate Full FQM sabotage adversary (`m_notes = 1`, `T = 1`, `W₀ = Bool`)
targeting two distinct honest verifiers (`id₁ = 0`, `id₂ = 1`). -/
noncomputable def concreteFullSabotageAdv :
    FullSabotageAdv concreteSimpleParams (concreteSymEnc concreteSimpleParams)
      (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams)) where
  m_notes _ := 1
  m_notes_poly := Cslib.PolynomiallyBounded.const 1
  m_notes_pos _ := by omega
  T _ := 1
  T_poly := Cslib.PolynomiallyBounded.const 1
  W₀ _ := Bool
  U _ _ _ := LinearIsometry.id
  E lam view :=
    let P := concreteSimpleParams
    let Enc := concreteSymEnc P
    let Sig := concreteSig P Enc
    let c₀ := (view.2 (0 : Fin 1)).1
    let σ₀ := (view.2 (0 : Fin 1)).2
    let q₀ : FullVerQuery P Enc Sig lam :=
      (⟨0, by simp [P, concreteSimpleParams]⟩, false, 0, c₀, σ₀)
    { toFun := fun ψ => WithLp.toLp 2 fun p =>
        if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2 = false ∧ p.2.2.1.2 = (c₀, σ₀) then
          ψ.ofLp (fun _ => p.2.2.1.1)
        else 0
      map_add' := fun _ _ => by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
      norm_map' := fun ψ => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        let e : (FullVerQuery P Enc Sig lam × Bool × (FullNoteBasis P Enc Sig lam × Bool)) ≃
            ((Fin 1 → Vec (2 * P.m lam)) ×
              (FullVerQuery P Enc Sig lam × Bool × Bool ×
                ((Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam))) :=
          { toFun := fun p => (fun _ => p.2.2.1.1, p.1, p.2.1, p.2.2.2, p.2.2.1.2)
            invFun := fun q => (q.2.1, q.2.2.1, ((q.1 0, q.2.2.2.2.1, q.2.2.2.2.2), q.2.2.2.1))
            left_inv := fun ⟨_, _, ⟨_, _, _⟩, _⟩ => rfl
            right_inv := fun ⟨xs, _, _, _, _, _⟩ => by
              refine Prod.ext (funext fun r => ?_)
                (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl)))
              fin_cases r; rfl }
        rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine sum_congr rfl fun xs _ => ?_
        rw [Finset.sum_eq_single (q₀, false, false, (c₀, σ₀))
          (fun a _ hne => by
            have hnot : ¬ (a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2.1 = false ∧ a.2.2.2 = (c₀, σ₀)) := by
              rintro ⟨h1, h2, h3, h4⟩
              exact hne (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
            change ‖if a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2.1 = false ∧
                a.2.2.2 = (c₀, σ₀) then _ else 0‖ ^ 2 = 0
            split_ifs; simp)
          (fun h => absurd (mem_univ _) h)]
        have hxs : (fun _ : Fin 1 => xs 0) = xs := funext fun r => by fin_cases r; rfl
        change ‖if q₀ = q₀ ∧ false = false ∧ false = false ∧ (c₀, σ₀) = (c₀, σ₀) then
          ψ.ofLp (fun _ => xs 0) else 0‖ ^ 2 = _
        simp [hxs] }
  id₁ _ _ := ⟨0, by simp [concreteSimpleParams]⟩
  id₂ _ _ := ⟨1, by simp [concreteSimpleParams]⟩

private theorem concreteFullCounterfeitAdv_E_ne_zero (lam : ℕ)
    (view : FullAdvView concreteSimpleParams (concreteSymEnc concreteSimpleParams)
      (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams))
      (fun _ => 1) lam)
    (ψ : EuclideanSpace ℂ (Fin 1 → Vec (2 * concreteSimpleParams.m lam)))
    (p : FullVerQuery concreteSimpleParams (concreteSymEnc concreteSimpleParams)
      (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams)) lam ×
      Bool × (Fin 2 → FullNoteBasis concreteSimpleParams (concreteSymEnc concreteSimpleParams)
        (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams)) lam) × Bool)
    (hp : (concreteFullCounterfeitAdv.E lam view ψ).ofLp p ≠ 0) :
    p.1.2.2.2.1 = (view.2 (0 : Fin 1)).1 ∧
    ∀ k : Fin 2, (p.2.2.1 k).2.1 = (view.2 (0 : Fin 1)).1 := by
  let P := concreteSimpleParams
  let Enc := concreteSymEnc P
  let Sig := concreteSig P Enc
  let c₀ := (view.2 (0 : Fin 1)).1
  let σ₀ := (view.2 (0 : Fin 1)).2
  let q₀ : FullVerQuery P Enc Sig lam :=
    (⟨0, by simp [P, concreteSimpleParams]⟩, false, 0, c₀, σ₀)
  have hval : (concreteFullCounterfeitAdv.E lam view ψ).ofLp p =
      if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2 = false ∧
          (p.2.2.1 0).2 = (c₀, σ₀) ∧ p.2.2.1 1 = (0, c₀, σ₀) then
        ψ.ofLp (fun _ => (p.2.2.1 0).1)
      else 0 := rfl
  rw [hval] at hp
  split_ifs at hp with h
  · refine ⟨congrArg (fun q => q.2.2.2.1) h.1, fun k => ?_⟩
    fin_cases k
    · exact congrArg Prod.fst h.2.2.2.1
    · exact congrArg (fun b => b.2.1) h.2.2.2.2
  · exact absurd rfl hp

private theorem concreteFullSabotageAdv_E_ne_zero (lam : ℕ)
    (view : FullAdvView concreteSimpleParams (concreteSymEnc concreteSimpleParams)
      (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams))
      (fun _ => 1) lam)
    (ψ : EuclideanSpace ℂ (Fin 1 → Vec (2 * concreteSimpleParams.m lam)))
    (p : FullVerQuery concreteSimpleParams (concreteSymEnc concreteSimpleParams)
      (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams)) lam ×
      Bool × FullNoteBasis concreteSimpleParams (concreteSymEnc concreteSimpleParams)
        (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams)) lam × Bool)
    (hp : (concreteFullSabotageAdv.E lam view ψ).ofLp p ≠ 0) :
    p.1.2.2.2.1 = (view.2 (0 : Fin 1)).1 ∧
    p.2.2.1.2.1 = (view.2 (0 : Fin 1)).1 := by
  let P := concreteSimpleParams
  let Enc := concreteSymEnc P
  let Sig := concreteSig P Enc
  let c₀ := (view.2 (0 : Fin 1)).1
  let σ₀ := (view.2 (0 : Fin 1)).2
  let q₀ : FullVerQuery P Enc Sig lam :=
    (⟨0, by simp [P, concreteSimpleParams]⟩, false, 0, c₀, σ₀)
  have hval : (concreteFullSabotageAdv.E lam view ψ).ofLp p =
      if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2 = false ∧ p.2.2.1.2 = (c₀, σ₀) then
        ψ.ofLp (fun _ => p.2.2.1.1)
      else 0 := rfl
  rw [hval] at hp
  split_ifs at hp with h
  · exact ⟨congrArg (fun q => q.2.2.2.1) h.1, congrArg Prod.fst h.2.2.2⟩
  · exact absurd rfl hp

/-- Joint non-vacuity witness for Full FQM correctness (`thm:correctness`), counterfeiting
security, and sabotage security (`thm:counterfeiting`), unconditionally inhabiting every
hypothesis on concrete non-degenerate schemes and adversaries. -/
theorem witness_fullFQM :
    (fullFQM concreteSimpleParams
      (concreteSymEnc concreteSimpleParams)
      (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams))).IsCorrect ∧
    Negligible (fun lam => Real.toNNReal (fullH0CounterfeitWin concreteFullCounterfeitAdv lam)) ∧
    Negligible (fun lam => Real.toNNReal (fullH0SabWin concreteFullSabotageAdv lam)) := by
  have hSigC : Negligible (fun lam =>
      Real.toNNReal (eufCmaWinProb
        (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams))
        (fullCounterfeitForger concreteFullCounterfeitAdv) lam)) := by
    have hzero : ∀ lam, eufCmaWinProb
        (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams))
        (fullCounterfeitForger concreteFullCounterfeitAdv) lam = 0 := fun lam => by
      refine eufCmaWinProb_fullCounterfeitForger_eq_zero concreteFullCounterfeitAdv lam
        (fun _ _ => rfl) ?_ ?_
      · intro view ψ p hp
        exact ⟨(0 : Fin 1), (concreteFullCounterfeitAdv_E_ne_zero lam view ψ p hp).1⟩
      · intro view ψ p k hp
        exact ⟨(0 : Fin 1), (concreteFullCounterfeitAdv_E_ne_zero lam view ψ p hp).2 k⟩
    simp_rw [hzero, Real.toNNReal_zero]
    exact negligible_zero
  have hSigS : Negligible (fun lam =>
      Real.toNNReal (eufCmaWinProb
        (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams))
        (fullSabotageForger concreteFullSabotageAdv) lam)) := by
    have hzero : ∀ lam, eufCmaWinProb
        (concreteSig concreteSimpleParams (concreteSymEnc concreteSimpleParams))
        (fullSabotageForger concreteFullSabotageAdv) lam = 0 := fun lam => by
      refine eufCmaWinProb_fullSabotageForger_eq_zero concreteFullSabotageAdv lam
        (fun _ _ => rfl) ?_ ?_
      · intro view ψ p hp
        exact ⟨(0 : Fin 1), (concreteFullSabotageAdv_E_ne_zero lam view ψ p hp).1⟩
      · intro view ψ p hp
        exact ⟨(0 : Fin 1), (concreteFullSabotageAdv_E_ne_zero lam view ψ p hp).2⟩
    simp_rw [hzero, Real.toNNReal_zero]
    exact negligible_zero
  exact ⟨fullFQM_correct concreteSimpleParams _ _,
    fullFQM_secure_counterfeiting concreteFullCounterfeitAdv hSigC
      (concreteSymEnc_cpa_negligible concreteSimpleParams _)
      (concreteSymEnc_cpa_negligible concreteSimpleParams _),
    fullFQM_secure_sabotage concreteFullSabotageAdv hSigS
      (concreteSymEnc_cpa_negligible concreteSimpleParams _)
      (concreteSymEnc_cpa_negligible concreteSimpleParams _)⟩

end Papers.arxiv_2110_09733
