module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov and Gautam Prakriya, "Direct
   Sum and Partitionability Testing over General Groups", lipics-icalp-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_33.Basic
public import Papers.lipics_icalp_2021_33.ChannelHypercontractivity
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-Channel Small-Set Expansion on the Boolean Hypercube

This module formalizes **Lemma 7** (parts i–iv) of Bogdanov–Prakriya (ICALP 2021), establishing
small-set expansion bounds for the four query channels arising in iterative plurality decoding
by factoring each 1-bit channel through `BEC(1/2)` (parts i, ii, iv) or
`BEC(1/4) ⊗ BEC(1 - √(2/3)) ⊗ BEC(1 - √(2/3))` (part iii).
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section QueryChannels

/-- A single coordinate's 4-tuple of query bits `(x_i, (x_π y)_i, (y_π x)_i, y_i)`. -/
abbrev Q4 := Bool × Bool × Bool × Bool

/-- 1-bit query tuple map `(π, x, y) ↦ (x, x_π y, y_π x, y)`. -/
def q1D (π x y : Bool) : Q4 :=
  (x, if π then x else y, if π then y else x, y)

/-- Coordinatewise 4-query vector `Queries(π; x, y) : ι → Q4`. -/
def testQueries {ι : Type*} (π x y : ι → Bool) : ι → Q4 :=
  fun i ↦ q1D (π i) (x i) (y i)

/-- The 4-tuple of query strings `(x, x_π y, y_π x, y)`. -/
def testQueriesTuple {ι : Type*} (π x y : ι → Bool) :
    (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) :=
  (x, mixBool π x y, mixBool π y x, y)

/-- Equivalence between `ι → Q4` and 4-tuples of Boolean strings `(ι → Bool)^4`. -/
def q4PiEquiv (ι : Type*) :
    (ι → Q4) ≃ (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) where
  toFun v := (fun i ↦ (v i).1, fun i ↦ (v i).2.1, fun i ↦ (v i).2.2.1, fun i ↦ (v i).2.2.2)
  invFun t i := (t.1 i, t.2.1 i, t.2.2.1 i, t.2.2.2 i)
  left_inv v := by ext i <;> rfl
  right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl

theorem q4PiEquiv_testQueries {ι : Type*} (π x y : ι → Bool) :
    q4PiEquiv ι (testQueries π x y) = testQueriesTuple π x y := by
  simp only [q4PiEquiv, testQueries, testQueriesTuple, q1D, Equiv.coe_fn_mk]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> (ext i; simp [mixBool_apply])

theorem q4PiEquiv_testQueries_eq {ι : Type*} (π x y : ι → Bool) :
    q4PiEquiv ι (testQueries π x y) = (x, mixBool π x y, mixBool π y x, y) :=
  q4PiEquiv_testQueries π x y

/-- Uniform PMF on a finite nonempty type `α`. -/
noncomputable def uniformFinPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0 : (Fintype.card α : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _))

theorem uniformFinPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformFinPMF α a = (Fintype.card α : ENNReal)⁻¹ := by
  simp [uniformFinPMF]

theorem uniformFinPMF_toReal {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (uniformFinPMF α a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The 1D output marginal distribution of `q1D π x y` for uniform `(π, x, y) ∈ Bool^3`. -/
noncomputable def q1DPMF : PMF Q4 :=
  (uniformFinPMF (Bool × Bool × Bool)).map fun t ↦ q1D t.1 t.2.1 t.2.2

/-- Equivalence between triples of Boolean vectors and vectors of Boolean triples. -/
private def boolTripleEquiv (ι : Type*) :
    ((ι → Bool) × (ι → Bool) × (ι → Bool)) ≃ (ι → Bool × Bool × Bool) where
  toFun t i := (t.1 i, t.2.1 i, t.2.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2.1, fun i ↦ (f i).2.2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv _ := rfl

/-- Product of `q1DPMF` over `ι` equals the pushforward of uniform `(π, x, y)` under
`testQueries`. -/
theorem pi_q1DPMF_eq_map {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Cslib.Probability.PMF.pi (fun _ : ι ↦ q1DPMF) =
      (uniformFinPMF ((ι → Bool) × (ι → Bool) × (ι → Bool))).map
        fun t ↦ testQueries t.1 t.2.1 t.2.2 := by
  have hpi_unif :
      Cslib.Probability.PMF.pi (fun _ : ι ↦ uniformFinPMF (Bool × Bool × Bool)) =
        (uniformFinPMF ((ι → Bool) × (ι → Bool) × (ι → Bool))).map
          (fun t i ↦ (t.1 i, t.2.1 i, t.2.2 i)) := by
    let e := boolTripleEquiv ι
    ext f
    rw [Cslib.Probability.PMF.pi_apply]
    simp only [uniformFinPMF_apply, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm f)]
    · have h1 : e (e.symm f) = f := e.apply_symm_apply f
      simp only [uniformFinPMF_apply, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
      have hEq : f = (fun i ↦ ((e.symm f).1 i, (e.symm f).2.1 i, (e.symm f).2.2 i)) := h1.symm
      rw [← hEq]
      simp only [↓reduceIte]
      rw [← ENNReal.inv_pow]
      congr 1
      norm_cast
      rw [show (2 : ℕ) ^ Fintype.card ι * (2 ^ Fintype.card ι * 2 ^ Fintype.card ι) =
        (2 ^ 3) ^ Fintype.card ι by rw [← pow_mul, mul_comm]; ring]
      norm_num
    · intro t _ ht
      have hne : f ≠ (fun i ↦ (t.1 i, t.2.1 i, t.2.2 i)) := fun h ↦
        ht (e.injective (by simpa [e, boolTripleEquiv] using h.symm))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc Cslib.Probability.PMF.pi (fun _ : ι ↦ q1DPMF)
      = (Cslib.Probability.PMF.pi (fun _ : ι ↦ uniformFinPMF (Bool × Bool × Bool))).map
          (fun f i ↦ q1D (f i).1 (f i).2.1 (f i).2.2) :=
        Cslib.Probability.PMF.pi_map _ _
    _ = ((uniformFinPMF ((ι → Bool) × (ι → Bool) × (ι → Bool))).map
          (fun t i ↦ (t.1 i, t.2.1 i, t.2.2 i))).map
          (fun f i ↦ q1D (f i).1 (f i).2.1 (f i).2.2) := by rw [hpi_unif]
    _ = (uniformFinPMF ((ι → Bool) × (ι → Bool) × (ι → Bool))).map
          fun t ↦ testQueries t.1 t.2.1 t.2.2 := by
        rw [PMF.map_comp]
        rfl

/-- Probability of an event `BAD : (ι → Q4) → Prop` under `pi (fun _ ↦ q1DPMF)` equals the
uniform probability over `(π, x, y)` that `BAD (testQueries π x y)`. -/
theorem sum_pi_q1DPMF_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (BAD : (ι → Q4) → Prop) [DecidablePred BAD] :
    (∑ v : ι → Q4, if BAD v then (Cslib.Probability.PMF.pi (fun _ : ι ↦ q1DPMF) v).toReal else 0) =
      ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries t.1 t.2.1 t.2.2)).card : ℝ) /
        ((Fintype.card (ι → Bool) : ℝ) ^ 3) := by
  have h1 :
      (∑ v : ι → Q4,
          if BAD v then (Cslib.Probability.PMF.pi (fun _ : ι ↦ q1DPMF) v).toReal else 0) =
        ∑ v : ι → Q4, (Cslib.Probability.PMF.pi (fun _ : ι ↦ q1DPMF) v).toReal *
          (if BAD v then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [h1, pi_q1DPMF_eq_map, Cslib.Probability.PMF.sum_map_mul]
  simp_rw [uniformFinPMF_toReal, Fintype.card_prod]
  have hcast : ((Fintype.card (ι → Bool) * (Fintype.card (ι → Bool) *
      Fintype.card (ι → Bool)) : ℕ) : ℝ)⁻¹ = ((Fintype.card (ι → Bool) : ℝ) ^ 3)⁻¹ := by
    push_cast; ring
  simp_rw [hcast]
  rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    div_eq_mul_inv, mul_comm]

/-- Helper: channel induced by a deterministic map `Φ : α → β → Q4` with uniform auxiliary seed
`β` and uniform input `α`. -/
noncomputable def auxMapChannel {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (Φ : α → β → Q4) : Channel α Q4 where
  input := uniformFinPMF α
  kernel := fun u ↦ (uniformFinPMF β).map (Φ u)

/-- Helper: `pi (fun _ ↦ uniformFinPMF α) = uniformFinPMF (ι → α)`. -/
theorem pi_uniformFinPMF {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] :
    Cslib.Probability.PMF.pi (fun _ : ι ↦ uniformFinPMF α) = uniformFinPMF (ι → α) := by
  ext u
  rw [Cslib.Probability.PMF.pi_apply, uniformFinPMF_apply]
  simp only [uniformFinPMF_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun]
  rw [Nat.cast_pow, ← ENNReal.inv_pow]

/-- Helper: probability of `BAD` under `(Channel.pi (fun _ ↦ auxMapChannel Φ)).kernel u` equals
the uniform average over `aux : ι → β`. -/
theorem sum_pi_auxMapChannel_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (Φ : α → β → Q4) (BAD : (ι → Q4) → Prop) [DecidablePred BAD] (u : ι → α) :
    (∑ v : ι → Q4, if BAD v then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel Φ)).kernel u v).toReal else 0) =
      ((univ.filter fun aux : ι → β ↦ BAD (fun i ↦ Φ (u i) (aux i))).card : ℝ) /
        (Fintype.card (ι → β) : ℝ) := by
  have hker :
      (Channel.pi (fun _ : ι ↦ auxMapChannel Φ)).kernel u =
        (uniformFinPMF (ι → β)).map (fun aux i ↦ Φ (u i) (aux i)) := by
    rw [Channel.pi_kernel]
    simp only [auxMapChannel, Cslib.Probability.PMF.pi_map, pi_uniformFinPMF]
  have h1 :
      (∑ v : ι → Q4, if BAD v then
          ((Channel.pi (fun _ : ι ↦ auxMapChannel Φ)).kernel u v).toReal else 0) =
        ∑ v : ι → Q4, ((Channel.pi (fun _ : ι ↦ auxMapChannel Φ)).kernel u v).toReal *
          (if BAD v then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [h1, hker, Cslib.Probability.PMF.sum_map_mul]
  simp_rw [uniformFinPMF_toReal]
  rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    div_eq_mul_inv, mul_comm]

/-- Helper: `(Channel.pi (fun _ ↦ C)).output` equals `PMF.pi (fun _ ↦ C.output)`. -/
theorem Channel.pi_output_const {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] (C : Channel α β) :
    (Channel.pi (fun _ : ι ↦ C)).output = Cslib.Probability.PMF.pi (fun _ : ι ↦ C.output) := by
  have hk : (Channel.pi (fun _ : ι ↦ C)).kernel =
      fun u ↦ Cslib.Probability.PMF.pi (fun i ↦ C.kernel (u i)) :=
    funext fun u ↦ Channel.pi_kernel _ u
  simp only [Channel.output_eq, Channel.pi_input, hk]
  exact (Cslib.Probability.PMF.pi_bind (fun _ : ι ↦ C.input) (fun _ ↦ C.kernel)).symm

private theorem toReal_bind_fintype {α β : Type*} [Fintype α] (p : PMF α) (k : α → PMF β)
    (b : β) :
    (p.bind k b).toReal = ∑ a : α, (p a).toReal * (k a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (k a) b)

private theorem toReal_map_uniformFinPMF {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (f : α → β) (b : β) :
    ((uniformFinPMF α).map f b).toReal =
      ∑ a : α, if b = f a then (Fintype.card α : ℝ)⁻¹ else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : b = f a
    · simp [h, uniformFinPMF_toReal]
    · simp [h]
  · intro a _
    by_cases h : b = f a
    · simp [h, PMF.apply_ne_top]
    · simp [h]

private theorem toReal_pure {β : Type*} [DecidableEq β] (a b : β) :
    (PMF.pure a b).toReal = if b = a then 1 else 0 := by
  by_cases h : b = a <;> simp [PMF.pure_apply, h]

private theorem becChannel_kernel_toReal (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (u : Bool) (o : Option Bool) :
    ((becChannel e he0 he1).kernel u o).toReal =
      match o with
      | none => e
      | some c => if c = u then 1 - e else 0 := by
  cases o with
  | none => simp [ENNReal.toReal_ofReal he0]
  | some c =>
    by_cases hc : c = u <;> simp [hc, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - e)]

/-! ### The four 1-bit query channels for Lemma 7 -/

/-- 1-bit query map for Lemma 7(i): `x ↦ q1D π (if π then x else z) y`. -/
def phi1 (x : Bool) (aux : Bool × Bool × Bool) : Q4 :=
  q1D aux.1 (if aux.1 then x else aux.2.2) aux.2.1

/-- Post-erasure kernel for Lemma 7(i) (`BEC(1/2)`). -/
noncomputable def K1 : Option Bool → PMF Q4
  | some x => (uniformFinPMF Bool).map fun y ↦ (x, x, y, y)
  | none => (uniformFinPMF (Bool × Bool)).map fun zy ↦ (zy.1, zy.2, zy.1, zy.2)

private theorem auxMapChannel_phi1_eq_comp :
    auxMapChannel phi1 = (becChannel (1 / 2) (by norm_num) (by norm_num)).comp K1 := by
  refine Channel.ext ?_ ?_
  · ext b
    simp [auxMapChannel, uniformFinPMF_apply, uniformBoolPMF_apply]
  · funext x; ext v
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    simp only [auxMapChannel, Channel.comp_kernel, toReal_bind_fintype, toReal_map_uniformFinPMF,
      becChannel_kernel_toReal, K1, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.card_prod, Fintype.card_bool, phi1, q1D]
    rcases v with ⟨a, b, c, d⟩
    cases x <;> cases a <;> cases b <;> cases c <;> cases d <;> simp <;> norm_num

private theorem auxMapChannel_phi1_output : (auxMapChannel phi1).output = q1DPMF := by
  ext v
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [Channel.output_eq, auxMapChannel, q1DPMF, toReal_bind_fintype,
    toReal_map_uniformFinPMF, uniformFinPMF_toReal, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool, phi1, q1D]
  rcases v with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> norm_num

/-- 1-bit query map for Lemma 7(ii):
`x ↦ q1D (xor π σ) (if σ then x else z) (if σ then z else x)`. -/
def phi2 (x : Bool) (aux : Bool × Bool × Bool) : Q4 :=
  q1D (xor aux.1 aux.2.1) (if aux.2.1 then x else aux.2.2) (if aux.2.1 then aux.2.2 else x)

/-- Post-erasure kernel for Lemma 7(ii) (`BEC(1/2)`). -/
noncomputable def K2 : Option Bool → PMF Q4
  | some x => PMF.pure (x, x, x, x)
  | none => (uniformFinPMF (Bool × Bool)).map fun bp ↦
      if bp.1 then (bp.2, bp.2, !bp.2, !bp.2) else (bp.2, !bp.2, bp.2, !bp.2)

private theorem auxMapChannel_phi2_eq_comp :
    auxMapChannel phi2 = (becChannel (1 / 2) (by norm_num) (by norm_num)).comp K2 := by
  refine Channel.ext ?_ ?_
  · ext b
    simp [auxMapChannel, uniformFinPMF_apply, uniformBoolPMF_apply]
  · funext x; ext v
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    simp only [auxMapChannel, Channel.comp_kernel, toReal_bind_fintype, toReal_map_uniformFinPMF,
      toReal_pure, becChannel_kernel_toReal, K2, Fintype.sum_option, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, phi2, q1D]
    rcases v with ⟨a, b, c, d⟩
    cases x <;> cases a <;> cases b <;> cases c <;> cases d <;> simp <;> norm_num

private theorem auxMapChannel_phi2_output : (auxMapChannel phi2).output = q1DPMF := by
  ext v
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [Channel.output_eq, auxMapChannel, q1DPMF, toReal_bind_fintype,
    toReal_map_uniformFinPMF, uniformFinPMF_toReal, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool, phi2, q1D]
  rcases v with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> norm_num

/-- 1-bit query map for Lemma 7(iv): `π ↦ q1D π z w`. -/
def phi4 (π : Bool) (aux : Bool × Bool) : Q4 :=
  q1D π aux.1 aux.2

/-- Post-erasure kernel for Lemma 7(iv) (`BEC(1/2)`). -/
noncomputable def K4 : Option Bool → PMF Q4
  | none => (uniformFinPMF Bool).map fun z ↦ (z, z, z, z)
  | some true => (uniformFinPMF Bool).map fun z ↦ (z, z, !z, !z)
  | some false => (uniformFinPMF Bool).map fun z ↦ (z, !z, z, !z)

private theorem auxMapChannel_phi4_eq_comp :
    auxMapChannel phi4 = (becChannel (1 / 2) (by norm_num) (by norm_num)).comp K4 := by
  refine Channel.ext ?_ ?_
  · ext b
    simp [auxMapChannel, uniformFinPMF_apply, uniformBoolPMF_apply]
  · funext π; ext v
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    simp only [auxMapChannel, Channel.comp_kernel, toReal_bind_fintype, toReal_map_uniformFinPMF,
      becChannel_kernel_toReal, K4, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.card_prod, Fintype.card_bool, phi4, q1D]
    rcases v with ⟨a, b, c, d⟩
    cases π <;> cases a <;> cases b <;> cases c <;> cases d <;> simp <;> norm_num

private theorem auxMapChannel_phi4_output : (auxMapChannel phi4).output = q1DPMF := by
  ext v
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [Channel.output_eq, auxMapChannel, q1DPMF, toReal_bind_fintype,
    toReal_map_uniformFinPMF, uniformFinPMF_toReal, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool, phi4, q1D]
  rcases v with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> norm_num

/-- 1-bit query map for Lemma 7(iii):
`(π, x, y) ↦ q1D (xor π σ) (if σ then x else z) (if σ then y else w)`. -/
def phi3 (pxy : Bool × Bool × Bool) (aux : Bool × Bool × Bool) : Q4 :=
  q1D (xor pxy.1 aux.1) (if aux.1 then pxy.2.1 else aux.2.1) (if aux.1 then pxy.2.2 else aux.2.2)

/-- Post-erasure kernel for Lemma 7(iii) (`BEC(1/4) ⊗ BEC(1 - √(2/3)) ⊗ BEC(1 - √(2/3))`). -/
noncomputable def K3 : Option Bool × Option Bool × Option Bool → PMF Q4
  | (none, _, _) => (uniformFinPMF Bool).map fun z ↦ (z, z, z, z)
  | (some π, some x, some y) => PMF.pure (if π then (x, y, x, y) else (x, x, y, y))
  | (some π, _, _) => (uniformFinPMF Bool).map fun z ↦
      if π then (z, z, !z, !z) else (z, !z, z, !z)

private theorem sqrt_two_thirds_bounds :
    (3 / 4 : ℝ) < Real.sqrt (2 / 3) ∧ Real.sqrt (2 / 3) < 9 / 11 := by
  constructor
  · rw [show (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) from
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (9 / 11 : ℝ) = Real.sqrt ((9 / 11) ^ 2) from
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 11)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem auxMapChannel_phi3_eq_comp :
    let e := 1 - Real.sqrt (2 / 3)
    have he0 : 0 ≤ e := by
      have h := sqrt_two_thirds_bounds.2; dsimp only [e]; linarith
    have he1 : e ≤ 1 := by
      have h := sqrt_two_thirds_bounds.1; dsimp only [e]; linarith
    let C := (becChannel (1 / 4) (by norm_num) (by norm_num)).prod
      ((becChannel e he0 he1).prod (becChannel e he0 he1))
    auxMapChannel phi3 = C.comp K3 := by
  intro e he0 he1 C
  have hsqrt_sq : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 :=
    Real.mul_self_sqrt (by norm_num)
  have h1me : 1 - e = Real.sqrt (2 / 3) := by dsimp only [e]; ring
  refine Channel.ext ?_ ?_
  · ext ⟨π, x, y⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    simp only [auxMapChannel, Channel.comp_input, C, Channel.prod_input_apply, becChannel_input,
      uniformFinPMF_toReal, ENNReal.toReal_mul, uniformBoolPMF_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Fintype.card_prod, Fintype.card_bool]
    norm_num
  · funext ⟨π, x, y⟩; ext v
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    have hL : ((auxMapChannel phi3).kernel (π, x, y) v).toReal =
        ∑ s : Bool, ∑ z : Bool, ∑ w : Bool,
          if v = phi3 (π, x, y) (s, z, w) then (1 / 8 : ℝ) else 0 := by
      simp only [auxMapChannel, toReal_map_uniformFinPMF, Fintype.sum_prod_type,
        Fintype.card_prod, Fintype.card_bool]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun z _ ↦
        Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> norm_num
    have hR : ((C.comp K3).kernel (π, x, y) v).toReal =
        (1 / 4 : ℝ) * (∑ z : Bool, if v = (z, z, z, z) then (1 / 2 : ℝ) else 0) +
        (1 / 4 : ℝ) * (∑ z : Bool,
          if v = (if π then (z, z, !z, !z) else (z, !z, z, !z)) then (1 / 2 : ℝ) else 0) +
        (1 / 2 : ℝ) *
          (if v = (if π then (x, y, x, y) else (x, x, y, y)) then (1 : ℝ) else 0) := by
      have hbindR :
          ((C.comp K3).kernel (π, x, y) v).toReal =
            ∑ o1 : Option Bool, ∑ o2 : Option Bool, ∑ o3 : Option Bool,
              ((becChannel (1 / 4) (by norm_num) (by norm_num)).kernel π o1).toReal *
              ((becChannel e he0 he1).kernel x o2).toReal *
              ((becChannel e he0 he1).kernel y o3).toReal *
              (K3 (o1, o2, o3) v).toReal := by
        simp only [Channel.comp_kernel, toReal_bind_fintype, Fintype.sum_prod_type, C,
          Channel.prod_kernel_apply, ENNReal.toReal_mul]
        refine Finset.sum_congr rfl fun o1 _ ↦ Finset.sum_congr rfl fun o2 _ ↦
          Finset.sum_congr rfl fun o3 _ ↦ by ring
      rw [hbindR]
      simp_rw [becChannel_kernel_toReal]
      have hK3_none : ∀ (o2 o3 : Option Bool),
          (K3 (none, o2, o3) v).toReal =
            ∑ z : Bool, if v = (z, z, z, z) then (1 / 2 : ℝ) else 0 := by
        intro o2 o3
        simp only [K3, toReal_map_uniformFinPMF, Fintype.card_bool]
        refine Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> norm_num
      have hK3_some_none : ∀ (b : Bool) (o3 : Option Bool),
          (K3 (some b, none, o3) v).toReal =
            ∑ z : Bool,
              if v = (if b then (z, z, !z, !z) else (z, !z, z, !z)) then (1 / 2 : ℝ) else 0 := by
        intro b o3
        simp only [K3, toReal_map_uniformFinPMF, Fintype.card_bool]
        refine Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> norm_num
      have hK3_some_some_none : ∀ (b c : Bool),
          (K3 (some b, some c, none) v).toReal =
            ∑ z : Bool,
              if v = (if b then (z, z, !z, !z) else (z, !z, z, !z)) then (1 / 2 : ℝ) else 0 := by
        intro b c
        simp only [K3, toReal_map_uniformFinPMF, Fintype.card_bool]
        refine Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> norm_num
      have hK3_all : ∀ (b c d : Bool),
          (K3 (some b, some c, some d) v).toReal =
            if v = (if b then (c, d, c, d) else (c, c, d, d)) then (1 : ℝ) else 0 := by
        intro b c d
        simp only [K3, toReal_pure]
      have hsum_opt : ∀ (u : Bool) (p : ℝ) (F : Option Bool → ℝ),
          (∑ o : Option Bool,
              (match o with | none => p | some c => if c = u then 1 - p else 0) * F o) =
            p * F none + (1 - p) * F (some u) := by
        intro u p F
        cases u <;> simp [Fintype.sum_option]
      have hsum_o1 :
          (∑ o1 : Option Bool, ∑ o2 : Option Bool, ∑ o3 : Option Bool,
            (match o1 with | none => (1 / 4 : ℝ) | some c => if c = π then 1 - 1 / 4 else 0) *
            (match o2 with | none => e | some c => if c = x then 1 - e else 0) *
            (match o3 with | none => e | some c => if c = y then 1 - e else 0) *
            (K3 (o1, o2, o3) v).toReal) =
          (1 / 4 : ℝ) * (e * (e * (K3 (none, none, none) v).toReal +
              (1 - e) * (K3 (none, none, some y) v).toReal) +
            (1 - e) * (e * (K3 (none, some x, none) v).toReal +
              (1 - e) * (K3 (none, some x, some y) v).toReal)) +
          (1 - 1 / 4 : ℝ) * (e * (e * (K3 (some π, none, none) v).toReal +
              (1 - e) * (K3 (some π, none, some y) v).toReal) +
            (1 - e) * (e * (K3 (some π, some x, none) v).toReal +
              (1 - e) * (K3 (some π, some x, some y) v).toReal)) := by
        have hstep : ∀ (o1 : Option Bool),
            (∑ o2 : Option Bool, ∑ o3 : Option Bool,
              (match o1 with | none => (1 / 4 : ℝ) | some c => if c = π then 1 - 1 / 4 else 0) *
              (match o2 with | none => e | some c => if c = x then 1 - e else 0) *
              (match o3 with | none => e | some c => if c = y then 1 - e else 0) *
              (K3 (o1, o2, o3) v).toReal) =
            (match o1 with | none => (1 / 4 : ℝ) | some c => if c = π then 1 - 1 / 4 else 0) *
              (e * (e * (K3 (o1, none, none) v).toReal +
                (1 - e) * (K3 (o1, none, some y) v).toReal) +
              (1 - e) * (e * (K3 (o1, some x, none) v).toReal +
                (1 - e) * (K3 (o1, some x, some y) v).toReal)) := by
          intro o1
          have hpull : ∀ o2 : Option Bool,
              (∑ o3 : Option Bool,
                (match o1 with | none => (1 / 4 : ℝ) | some c => if c = π then 1 - 1 / 4 else 0) *
                (match o2 with | none => e | some c => if c = x then 1 - e else 0) *
                (match o3 with | none => e | some c => if c = y then 1 - e else 0) *
                (K3 (o1, o2, o3) v).toReal) =
              ((match o1 with | none => (1 / 4 : ℝ) | some c => if c = π then 1 - 1 / 4 else 0) *
                (match o2 with | none => e | some c => if c = x then 1 - e else 0)) *
                (e * (K3 (o1, o2, none) v).toReal + (1 - e) * (K3 (o1, o2, some y) v).toReal) := by
            intro o2
            rw [← hsum_opt y e (fun o3 ↦ (K3 (o1, o2, o3) v).toReal), Finset.mul_sum]
            refine Finset.sum_congr rfl fun o3 _ ↦ by ring
          simp_rw [hpull, mul_assoc, ← Finset.mul_sum]
          congr 1
          exact hsum_opt x e (fun o2 ↦
            e * (K3 (o1, o2, none) v).toReal + (1 - e) * (K3 (o1, o2, some y) v).toReal)
        simp_rw [hstep]
        exact hsum_opt π (1 / 4) _
      rw [hsum_o1, hK3_none, hK3_none, hK3_none, hK3_none, hK3_some_none, hK3_some_none,
        hK3_some_some_none, hK3_all]
      have hcoef1 : (1 - 1 / 4 : ℝ) * (e * e + e * (1 - e) + (1 - e) * e) = 1 / 4 := by
        have hsq : (1 - e) * (1 - e) = 2 / 3 := by rw [h1me, hsqrt_sq]
        nlinarith
      have hcoef2 : (1 - 1 / 4 : ℝ) * ((1 - e) * (1 - e)) = 1 / 2 := by
        rw [h1me, hsqrt_sq]; norm_num
      set S1 := ∑ z : Bool, if v = (z, z, z, z) then (1 / 2 : ℝ) else 0
      set S2 := ∑ z : Bool,
        if v = (if π then (z, z, !z, !z) else (z, !z, z, !z)) then (1 / 2 : ℝ) else 0
      set S3 := if v = (if π then (x, y, x, y) else (x, x, y, y)) then (1 : ℝ) else 0
      calc
        (1 / 4 : ℝ) * (e * (e * S1 + (1 - e) * S1) + (1 - e) * (e * S1 + (1 - e) * S1)) +
            (1 - 1 / 4 : ℝ) * (e * (e * S2 + (1 - e) * S2) + (1 - e) * (e * S2 + (1 - e) * S3))
            = (1 / 4 : ℝ) * S1 +
              ((1 - 1 / 4 : ℝ) * (e * e + e * (1 - e) + (1 - e) * e)) * S2 +
              ((1 - 1 / 4 : ℝ) * ((1 - e) * (1 - e))) * S3 := by ring
        _ = (1 / 4 : ℝ) * S1 + (1 / 4 : ℝ) * S2 + (1 / 2 : ℝ) * S3 := by
              rw [hcoef1, hcoef2]
    rw [hL, hR]
    rcases v with ⟨a, b, c, d⟩
    cases π <;> cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;>
      simp [phi3, q1D] <;> norm_num

private theorem auxMapChannel_phi3_output : (auxMapChannel phi3).output = q1DPMF := by
  ext v
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [Channel.output_eq, auxMapChannel, q1DPMF, toReal_bind_fintype,
    toReal_map_uniformFinPMF, uniformFinPMF_toReal, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool, phi3, q1D]
  rcases v with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> norm_num

end QueryChannels

section Lemma7

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper for Lemma 7: convert a uniform-auxiliary probability over `ι → β` to a tuple of
Boolean vectors via an equivalence. -/
private theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (univ.filter fun a : α ↦ P (e a)).card = (univ.filter P).card := by
  refine Finset.card_bij (fun a _ ↦ e a) ?_ ?_ ?_
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ha
  · intro a₁ _ a₂ _ h; exact e.injective h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp [hb]

private theorem card_bool_pow_three :
    (Fintype.card (ι → Bool) : ℝ) ^ 3 = (Fintype.card (ι → Bool × Bool × Bool) : ℝ) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
  norm_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem card_bool_pow_two :
    (Fintype.card (ι → Bool) : ℝ) ^ 2 = (Fintype.card (ι → Bool × Bool) : ℝ) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
  norm_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem sum_pi_auxMapChannel_input_indicator {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (φ : α → β → Q4) (A : (ι → α) → Prop) [DecidablePred A] :
    (∑ x : ι → α, if A x then
      ((Channel.pi (fun _ : ι ↦ auxMapChannel φ)).input x).toReal else 0) =
    ((univ.filter A).card : ℝ) / (Fintype.card (ι → α) : ℝ) := by
  simp only [Channel.pi_input, auxMapChannel]
  rw [pi_uniformFinPMF]
  simp_rw [uniformFinPMF_toReal]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]

/-- **Lemma 7(i)**: `μ_x(A₁) ≤ 21^2 * ρ^(4/3)` where
`A₁ = {x | Pr_{π, y, z}[Queries(π; x_π z, y) ∈ BAD] ≥ 1/21}`. -/
theorem lemma7_i (BAD : (ι → Q4) → Prop) [DecidablePred BAD] :
    let ρ := ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries t.1 t.2.1 t.2.2)).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3)
    let A₁ : (ι → Bool) → Prop := fun x ↦
      (1 / 21 : ℝ) ≤ ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1)).card : ℝ) /
          ((Fintype.card (ι → Bool) : ℝ) ^ 3)
    ((univ.filter A₁).card : ℝ) / (Fintype.card (ι → Bool) : ℝ) ≤
      (21 : ℝ) ^ 2 * ρ ^ ((4 : ℝ) / 3) := by
  classical
  intro ρ A₁
  have h1D : IsHypercontractive (auxMapChannel phi1) 2 (3 / 2) := by
    rw [auxMapChannel_phi1_eq_comp]
    exact (becChannel_isHypercontractive (e := 1 / 2) (p := 2) (q := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comp (by norm_num)
  have hpi := IsHypercontractive.pi (fun _ : ι ↦ auxMapChannel phi1) (by norm_num) (by norm_num)
    (fun _ ↦ h1D)
  let e := boolTripleEquiv ι
  have hcard_eq : ∀ x : ι → Bool,
      ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1)).card : ℝ) /
          ((Fintype.card (ι → Bool) : ℝ) ^ 3) =
      ∑ v : ι → Q4, if BAD v then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel phi1)).kernel x v).toReal else 0 := by
    intro x
    rw [sum_pi_auxMapChannel_kernel]
    have hbij :
        (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1)).card =
        (univ.filter fun aux : ι → Bool × Bool × Bool ↦
          BAD (fun i ↦ phi1 (x i) (aux i))).card := by
      rw [← card_filter_equiv e (fun aux ↦ BAD (fun i ↦ phi1 (x i) (aux i)))]
      congr 1; ext t; simp only [mem_filter, mem_univ, true_and]
      have hfun : testQueries t.1 (mixBool t.1 x t.2.2) t.2.1 = fun i ↦ phi1 (x i) (e t i) := by
        funext i; simp [e, boolTripleEquiv, phi1, testQueries, mixBool_apply]
      rw [hfun]
    rw [hbij, card_bool_pow_three]
  have hsse := small_set_expansion (p := 2) (q := 3 / 2) (θ := 1 / 21)
    (by norm_num) (by norm_num) (by norm_num) hpi BAD A₁ (fun x hx ↦ by rw [← hcard_eq x]; exact hx)
  have hL := sum_pi_auxMapChannel_input_indicator phi1 A₁
  have hR :
      (∑ v : ι → Q4, if BAD v then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel phi1)).output v).toReal else 0) = ρ := by
    rw [Channel.pi_output_const, auxMapChannel_phi1_output, sum_pi_q1DPMF_indicator]
  rw [hL, hR] at hsse
  refine hsse.trans_eq ?_
  have hexp : (2 : ℝ) / (3 / 2) = 4 / 3 := by norm_num
  have hden : ((1 / 21 : ℝ) ^ (2 : ℝ)) = 1 / (21 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hexp, hden]
  ring

/-- **Lemma 7(ii)**: `μ_x(A₂) ≤ 21^2 * ρ^(4/3)` where
`A₂ = {x | Pr_{π, σ, z}[Queries(π ⊕ σ; x_σ z, z_σ x) ∈ BAD] ≥ 1/21}`. -/
theorem lemma7_ii (BAD : (ι → Q4) → Prop) [DecidablePred BAD] :
    let ρ := ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries t.1 t.2.1 t.2.2)).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3)
    let A₂ : (ι → Bool) → Prop := fun x ↦
      (1 / 21 : ℝ) ≤ ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries (fun i ↦ xor (t.1 i) (t.2.1 i)) (mixBool t.2.1 x t.2.2)
          (mixBool t.2.1 t.2.2 x))).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3)
    ((univ.filter A₂).card : ℝ) / (Fintype.card (ι → Bool) : ℝ) ≤
      (21 : ℝ) ^ 2 * ρ ^ ((4 : ℝ) / 3) := by
  classical
  intro ρ A₂
  have h1D : IsHypercontractive (auxMapChannel phi2) 2 (3 / 2) := by
    rw [auxMapChannel_phi2_eq_comp]
    exact (becChannel_isHypercontractive (e := 1 / 2) (p := 2) (q := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comp (by norm_num)
  have hpi := IsHypercontractive.pi (fun _ : ι ↦ auxMapChannel phi2) (by norm_num) (by norm_num)
    (fun _ ↦ h1D)
  let e := boolTripleEquiv ι
  have hcard_eq : ∀ x : ι → Bool,
      ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries (fun i ↦ xor (t.1 i) (t.2.1 i)) (mixBool t.2.1 x t.2.2)
          (mixBool t.2.1 t.2.2 x))).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3) =
      ∑ v : ι → Q4, if BAD v then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel phi2)).kernel x v).toReal else 0 := by
    intro x
    rw [sum_pi_auxMapChannel_kernel]
    have hbij :
        (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries (fun i ↦ xor (t.1 i) (t.2.1 i)) (mixBool t.2.1 x t.2.2)
            (mixBool t.2.1 t.2.2 x))).card =
        (univ.filter fun aux : ι → Bool × Bool × Bool ↦
          BAD (fun i ↦ phi2 (x i) (aux i))).card := by
      rw [← card_filter_equiv e (fun aux ↦ BAD (fun i ↦ phi2 (x i) (aux i)))]
      congr 1; ext t; simp only [mem_filter, mem_univ, true_and]
      have hfun : testQueries (fun i ↦ xor (t.1 i) (t.2.1 i)) (mixBool t.2.1 x t.2.2)
          (mixBool t.2.1 t.2.2 x) = fun i ↦ phi2 (x i) (e t i) := by
        funext i; simp [e, boolTripleEquiv, phi2, testQueries, mixBool_apply]
      rw [hfun]
    rw [hbij, card_bool_pow_three]
  have hsse := small_set_expansion (p := 2) (q := 3 / 2) (θ := 1 / 21)
    (by norm_num) (by norm_num) (by norm_num) hpi BAD A₂ (fun x hx ↦ by rw [← hcard_eq x]; exact hx)
  have hL := sum_pi_auxMapChannel_input_indicator phi2 A₂
  have hR :
      (∑ v : ι → Q4, if BAD v then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel phi2)).output v).toReal else 0) = ρ := by
    rw [Channel.pi_output_const, auxMapChannel_phi2_output, sum_pi_q1DPMF_indicator]
  rw [hL, hR] at hsse
  refine hsse.trans_eq ?_
  have hexp : (2 : ℝ) / (3 / 2) = 4 / 3 := by norm_num
  have hden : ((1 / 21 : ℝ) ^ (2 : ℝ)) = 1 / (21 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hexp, hden]
  ring

/-- **Lemma 7(iii)**: `μ_{π, x, y}(A₃) ≤ 7^2 * ρ^(2 / (1 + √(2/3))) ≤ 7^2 * ρ^(11/10)` where
`A₃ = {(π, x, y) | Pr_{σ, z, w}[Queries(π ⊕ σ; x_σ z, y_σ w) ∈ BAD] ≥ 1/7}`. -/
theorem lemma7_iii (BAD : (ι → Q4) → Prop) [DecidablePred BAD] :
    let ρ := ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries t.1 t.2.1 t.2.2)).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3)
    let A₃ : (ι → Bool) × (ι → Bool) × (ι → Bool) → Prop := fun pxy ↦
      (1 / 7 : ℝ) ≤ ((univ.filter fun szw : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries (fun i ↦ xor (pxy.1 i) (szw.1 i)) (mixBool szw.1 pxy.2.1 szw.2.1)
          (mixBool szw.1 pxy.2.2 szw.2.2))).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3)
    ((univ.filter A₃).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3) ≤
      (7 : ℝ) ^ 2 * ρ ^ (2 / (1 + Real.sqrt (2 / 3))) ∧
    (7 : ℝ) ^ 2 * ρ ^ (2 / (1 + Real.sqrt (2 / 3))) ≤ (7 : ℝ) ^ 2 * ρ ^ ((11 : ℝ) / 10) := by
  classical
  intro ρ A₃
  have hsqrt := sqrt_two_thirds_bounds
  let e : ℝ := 1 - Real.sqrt (2 / 3)
  let q : ℝ := 1 + Real.sqrt (2 / 3)
  have he0 : 0 ≤ e := by dsimp only [e]; linarith
  have he12 : e ≤ 1 / 2 := by dsimp only [e]; linarith
  have hq_gt : 1 < q := by dsimp only [q]; linarith
  have hq_le : q ≤ 2 := by dsimp only [q]; linarith
  have hbec_pi : IsHypercontractive (becChannel (1 / 4) (by norm_num) (by norm_num)) 2 q :=
    becChannel_isHypercontractive (by norm_num) (by norm_num) hq_gt hq_le (by
      dsimp only [q]; linarith)
  have hbec_xy : IsHypercontractive (becChannel e he0 (by linarith)) 2 q :=
    becChannel_isHypercontractive he0 he12 hq_gt hq_le (by
      dsimp only [e, q]; linarith)
  have h1D : IsHypercontractive (auxMapChannel phi3) 2 q := by
    have hcomp := auxMapChannel_phi3_eq_comp
    dsimp only at hcomp
    rw [hcomp]
    have hprod := hbec_pi.prod (by norm_num) (by linarith)
      (hbec_xy.prod (by norm_num) (by linarith) hbec_xy)
    exact hprod.comp (by linarith)
  have hpi := IsHypercontractive.pi (fun _ : ι ↦ auxMapChannel phi3) (by norm_num) (by linarith)
    (fun _ ↦ h1D)
  let e3 := boolTripleEquiv ι
  let A₃' : (ι → Bool × Bool × Bool) → Prop := fun f ↦ A₃ (e3.symm f)
  have hcard_eq : ∀ f : ι → Bool × Bool × Bool,
      ((univ.filter fun szw : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries (fun i ↦ xor ((e3.symm f).1 i) (szw.1 i))
          (mixBool szw.1 (e3.symm f).2.1 szw.2.1)
          (mixBool szw.1 (e3.symm f).2.2 szw.2.2))).card : ℝ) /
            ((Fintype.card (ι → Bool) : ℝ) ^ 3) =
      ∑ v : ι → Q4, if BAD v then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel phi3)).kernel f v).toReal else 0 := by
    intro f
    rw [sum_pi_auxMapChannel_kernel]
    have hbij :
        (univ.filter fun szw : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries (fun i ↦ xor ((e3.symm f).1 i) (szw.1 i))
            (mixBool szw.1 (e3.symm f).2.1 szw.2.1)
            (mixBool szw.1 (e3.symm f).2.2 szw.2.2))).card =
        (univ.filter fun aux : ι → Bool × Bool × Bool ↦
          BAD (fun i ↦ phi3 (f i) (aux i))).card := by
      rw [← card_filter_equiv e3 (fun aux ↦ BAD (fun i ↦ phi3 (f i) (aux i)))]
      congr 1; ext szw; simp only [mem_filter, mem_univ, true_and]
      have hfun : testQueries (fun i ↦ xor ((e3.symm f).1 i) (szw.1 i))
          (mixBool szw.1 (e3.symm f).2.1 szw.2.1)
          (mixBool szw.1 (e3.symm f).2.2 szw.2.2) = fun i ↦ phi3 (f i) (e3 szw i) := by
        funext i; simp [e3, boolTripleEquiv, phi3, testQueries, mixBool_apply]
      rw [hfun]
    rw [hbij, card_bool_pow_three]
  have hsse := small_set_expansion (p := 2) (q := q) (θ := 1 / 7)
    (by norm_num) (by linarith) (by norm_num) hpi BAD A₃' (fun f hf ↦ by
      rw [← hcard_eq f]; exact hf)
  have hL :
      (∑ f : ι → Bool × Bool × Bool, if A₃' f then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel phi3)).input f).toReal else 0) =
      ((univ.filter A₃).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3) := by
    rw [sum_pi_auxMapChannel_input_indicator]
    have hbij : (univ.filter A₃').card = (univ.filter A₃).card := by
      have h := card_filter_equiv e3.symm A₃
      simpa only [A₃'] using h
    rw [hbij]
    congr 1
    exact card_bool_pow_three.symm
  have hR :
      (∑ v : ι → Q4, if BAD v then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel phi3)).output v).toReal else 0) = ρ := by
    rw [Channel.pi_output_const, auxMapChannel_phi3_output, sum_pi_q1DPMF_indicator]
  rw [hL, hR] at hsse
  have hden : ((1 / 7 : ℝ) ^ (2 : ℝ)) = 1 / (7 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpart1 : ((univ.filter A₃).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3) ≤
      (7 : ℝ) ^ 2 * ρ ^ (2 / (1 + Real.sqrt (2 / 3))) := by
    refine hsse.trans_eq ?_
    rw [hden]
    dsimp only [q]
    ring
  refine ⟨hpart1, ?_⟩
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    dsimp only [ρ]
    rw [div_le_one (by positivity)]
    have hcard_le :
        (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries t.1 t.2.1 t.2.2)).card ≤
        Fintype.card ((ι → Bool) × (ι → Bool) × (ι → Bool)) := Finset.card_filter_le _ _
    have hnat : (Fintype.card ((ι → Bool) × (ι → Bool) × (ι → Bool)) : ℝ) =
        (Fintype.card (ι → Bool) : ℝ) ^ 3 := by
      simp only [Fintype.card_prod]; push_cast; ring
    exact (Nat.cast_le.mpr hcard_le).trans_eq hnat
  have hexp_ge : (11 : ℝ) / 10 ≤ 2 / (1 + Real.sqrt (2 / 3)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hρz : ρ = 0
  · rw [hρz, Real.zero_rpow (by positivity), Real.zero_rpow (by norm_num)]
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hρ0 (Ne.symm hρz)) hρ1 hexp_ge

/-- **Lemma 7(iv)**: `μ_π(A₄) ≤ 7^2 * ρ^(4/3)` where
`A₄ = {π | Pr_{z, w}[Queries(π; z, w) ∈ BAD] ≥ 1/7}`. -/
theorem lemma7_iv (BAD : (ι → Q4) → Prop) [DecidablePred BAD] :
    let ρ := ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries t.1 t.2.1 t.2.2)).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3)
    let A₄ : (ι → Bool) → Prop := fun π ↦
      (1 / 7 : ℝ) ≤ ((univ.filter fun zw : (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries π zw.1 zw.2)).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 2)
    ((univ.filter A₄).card : ℝ) / (Fintype.card (ι → Bool) : ℝ) ≤
      (7 : ℝ) ^ 2 * ρ ^ ((4 : ℝ) / 3) := by
  classical
  intro ρ A₄
  have h1D : IsHypercontractive (auxMapChannel phi4) 2 (3 / 2) := by
    rw [auxMapChannel_phi4_eq_comp]
    exact (becChannel_isHypercontractive (e := 1 / 2) (p := 2) (q := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comp (by norm_num)
  have hpi := IsHypercontractive.pi (fun _ : ι ↦ auxMapChannel phi4) (by norm_num) (by norm_num)
    (fun _ ↦ h1D)
  let e2 : ((ι → Bool) × (ι → Bool)) ≃ (ι → Bool × Bool) :=
    { toFun := fun t i ↦ (t.1 i, t.2 i)
      invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      left_inv := fun ⟨a, b⟩ ↦ rfl
      right_inv := fun f ↦ by ext i <;> rfl }
  have hcard_eq : ∀ π : ι → Bool,
      ((univ.filter fun zw : (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries π zw.1 zw.2)).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 2) =
      ∑ v : ι → Q4, if BAD v then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel phi4)).kernel π v).toReal else 0 := by
    intro π
    rw [sum_pi_auxMapChannel_kernel]
    have hbij :
        (univ.filter fun zw : (ι → Bool) × (ι → Bool) ↦ BAD (testQueries π zw.1 zw.2)).card =
        (univ.filter fun aux : ι → Bool × Bool ↦ BAD (fun i ↦ phi4 (π i) (aux i))).card :=
      card_filter_equiv e2 (fun aux ↦ BAD (fun i ↦ phi4 (π i) (aux i)))
    rw [hbij, card_bool_pow_two]
  have hsse := small_set_expansion (p := 2) (q := 3 / 2) (θ := 1 / 7)
    (by norm_num) (by norm_num) (by norm_num) hpi BAD A₄ (fun π hπ ↦ by rw [← hcard_eq π]; exact hπ)
  have hL := sum_pi_auxMapChannel_input_indicator phi4 A₄
  have hR :
      (∑ v : ι → Q4, if BAD v then
        ((Channel.pi (fun _ : ι ↦ auxMapChannel phi4)).output v).toReal else 0) = ρ := by
    rw [Channel.pi_output_const, auxMapChannel_phi4_output, sum_pi_q1DPMF_indicator]
  rw [hL, hR] at hsse
  refine hsse.trans_eq ?_
  have hexp : (2 : ℝ) / (3 / 2) = 4 / 3 := by norm_num
  have hden : ((1 / 7 : ℝ) ^ (2 : ℝ)) = 1 / (7 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hexp, hden]
  ring

end Lemma7

end Papers.lipics_icalp_2021_33
