module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Arnaud Fobasso
   Tchinda, Yuming Feng, Selestin Ndjeya, "A non commutative generalization BL-rings",
   arXiv:2104.08907v1, https://arxiv.org/abs/2104.08907v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2104_08907.Representation

/-!
# Noncommutative Proposition 4.4: Subdirect Embedding into Special Primary Rings

This module proves Proposition 4.4 (`\label{prop7}`) of Tsafack, Tchinda, Feng, and Ndjeya,
*A non commutative generalization BL-rings* (`arXiv:2104.08907`, lines 591–599), in full
noncommutative generality for every unital pseudo BL-ring `(R : Type u) [Ring R]`:

1. `exists_injective_simple_of_algebra`: every nontrivial unital algebra `(A : Type u)` over a
   field `(F : Type v)` embeds injectively into the simple quotient ring `Module.End F V ⧸ J`,
   where `V := (ℕ × A) →₀ A` and `J` is the unique maximal two-sided ideal of operators of
   `F`-rank strictly less than `Module.rank F V`.
2. `ratLocRing`: central positive-integer localization of a torsion-free unital ring `S : Type u`
   carrying a canonical `Algebra ℚ (ratLocRing S)` structure and an injective ring homomorphism
   `S →+* ratLocRing S`.
3. `exists_injective_specialPrimary_of_subdirectlyIrreducible`: every subdirectly irreducible
   unital pseudo BL-ring `(S : Type u)` embeds injectively into a special primary ring (either
   a simple quotient `Module.End F V ⧸ J` when `S` is torsion-free or has prime characteristic `p`,
   or `S` itself when minimal prime-power torsion `p ^ k` occurs with `k ≥ 2`).
4. `exists_injective_pi_specialPrimary`: combining Birkhoff's subdirect decomposition
   (`exists_maximal_not_mem_twoSidedIdeal`) with
   `exists_injective_specialPrimary_of_subdirectlyIrreducible`, every unital pseudo BL-ring
   `(R : Type u) [Ring R]` embeds into a direct product of special primary rings.

## Main declarations

- `Papers.arxiv_2104_08907.exists_injective_simple_of_algebra`
- `Papers.arxiv_2104_08907.ratLocRing`
- `Papers.arxiv_2104_08907.exists_injective_specialPrimary_of_subdirectlyIrreducible`
- `Papers.arxiv_2104_08907.exists_injective_pi_specialPrimary`

## Source correspondence

- `A_Non_Commutative_generalization_BL-ring.tex`
  (`arXiv:2104.08907`), Proposition 4.4 (`\label{prop7}`, line 591):
  `exists_injective_pi_specialPrimary`.
-/

@[expose] public section

namespace Papers.arxiv_2104_08907

section SimpleEmbedding

/-- Any simple unital ring (`IsSimpleRing`) is a special primary ring with unique maximal ideal
`⊥`. -/
theorem isSpecialPrimaryRing_of_isSimpleRing {Q : Type*} [Ring Q] (hsimple : IsSimpleRing Q) :
    IsSpecialPrimaryRing Q := by
  have hmax : (⊥ : TwoSidedIdeal Q).IsMaximal :=
    TwoSidedIdeal.isMaximal_bot_iff_isSimpleRing.mpr hsimple
  refine ⟨⊥, hmax, fun N hN ↦ ?_, fun I hI1 ↦ ⟨1, le_rfl, ?_⟩⟩
  · by_contra hne
    have hlt : (⊥ : TwoSidedIdeal Q) < N := lt_of_le_of_ne bot_le (Ne.symm hne)
    exact hN.ne_top (hmax.isCoatom.2 N hlt)
  · rw [pow_one]
    by_contra hne
    have hlt : (⊥ : TwoSidedIdeal Q) < I := lt_of_le_of_ne bot_le (Ne.symm hne)
    exact hI1 (hmax.isCoatom.2 I hlt)

/-- Every nontrivial unital algebra `(A : Type u)` over a field `(F : Type v)` embeds injectively
into a simple unital ring `(Q : Type u)` (`IsSimpleRing Q`). -/
theorem exists_injective_simple_of_algebra.{u, v} {F : Type v} [Field F] {A : Type u} [Ring A]
    [Algebra F A] [Nontrivial A] :
    ∃ (Q : Type u) (_ : Ring Q), IsSimpleRing Q ∧ ∃ f : A →+* Q, Function.Injective f := by
  classical
  let φ : A →+* Module.End F ((ℕ × A) →₀ A) :=
    { toFun := fun a ↦
        { toFun := fun f ↦ f.mapRange (a * ·) (mul_zero a)
          map_add' := fun f g ↦ Finsupp.ext fun p ↦ by
            simp only [Finsupp.mapRange_apply, Finsupp.add_apply, mul_add]
          map_smul' := fun c f ↦ Finsupp.ext fun p ↦ by
            simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, RingHom.id_apply,
              Algebra.smul_def]
            rw [← mul_assoc, ← Algebra.commutes c a, mul_assoc] }
      map_one' := LinearMap.ext fun f ↦ Finsupp.ext fun p ↦ by
        simp only [Finsupp.mapRange_apply, one_mul, LinearMap.coe_mk, AddHom.coe_mk,
          one_apply_eq_self]
      map_mul' := fun a b ↦ LinearMap.ext fun f ↦ Finsupp.ext fun p ↦ by
        simp only [Finsupp.mapRange_apply, LinearMap.coe_mk, AddHom.coe_mk,
          mul_apply_eq_comp, mul_assoc]
      map_zero' := LinearMap.ext fun f ↦ Finsupp.ext fun p ↦ by
        simp only [Finsupp.mapRange_apply, zero_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
      map_add' := fun a b ↦ LinearMap.ext fun f ↦ Finsupp.ext fun p ↦ by
        simp only [Finsupp.mapRange_apply, add_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, Finsupp.add_apply] }
  let V : Type u := (ℕ × A) →₀ A
  have hcard_inf : Cardinal.aleph0 ≤ Cardinal.mk (ℕ × A) := by
    have hinj : Function.Injective (fun n : ℕ ↦ (n, (0 : A))) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hle : Cardinal.lift.{u} (Cardinal.mk ℕ) ≤ Cardinal.lift.{0} (Cardinal.mk (ℕ × A)) :=
      Cardinal.lift_mk_le'.mpr ⟨⟨_, hinj⟩⟩
    rwa [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] at hle
  have hrankV : Module.rank F V = Cardinal.mk (ℕ × A) := by
    have hrf : Module.rank F V = Cardinal.mk (ℕ × A) * Module.rank F A := by
      simpa only [V] using (rank_finsupp' F A (ℕ × A))
    let bA := Module.Free.chooseBasis F A
    have hleA : Module.rank F A ≤ Cardinal.mk A := by
      rw [← bA.mk_eq_rank'']
      exact Cardinal.mk_le_of_injective bA.injective
    have hA_le_prod : Cardinal.mk A ≤ Cardinal.mk (ℕ × A) := by
      have hinj : Function.Injective (fun a : A ↦ ((0 : ℕ), a)) :=
        fun _ _ h ↦ (Prod.ext_iff.mp h).2
      simpa only [Cardinal.lift_id] using Cardinal.mk_le_of_injective hinj
    have hrankA_pos : Module.rank F A ≠ 0 :=
      ne_of_gt (rank_pos_iff_nontrivial.mpr inferInstance)
    rw [hrf]
    exact Cardinal.mul_eq_left hcard_inf (hleA.trans hA_le_prod) hrankA_pos
  have haleph_V : Cardinal.aleph0 ≤ Module.rank F V := hrankV.symm ▸ hcard_inf
  let Jcarrier : Set (Module.End F V) :=
    {T : Module.End F V | Module.rank F (LinearMap.range T) < Module.rank F V}
  have h0J : (0 : Module.End F V) ∈ Jcarrier := by
    change Module.rank F (LinearMap.range (0 : Module.End F V)) < Module.rank F V
    rw [LinearMap.range_zero, rank_bot]
    exact lt_of_lt_of_le Cardinal.aleph0_pos haleph_V
  have haddJ : ∀ {T₁ T₂ : Module.End F V}, T₁ ∈ Jcarrier → T₂ ∈ Jcarrier → T₁ + T₂ ∈ Jcarrier := by
    intro T₁ T₂ h₁ h₂
    change Module.rank F (LinearMap.range (T₁ + T₂)) < Module.rank F V
    have hsub : LinearMap.range (T₁ + T₂) ≤ LinearMap.range T₁ ⊔ LinearMap.range T₂ :=
      LinearMap.range_add_le T₁ T₂
    have hle1 : Module.rank F (LinearMap.range (T₁ + T₂)) ≤
        Module.rank F ↥(LinearMap.range T₁ ⊔ LinearMap.range T₂) := Submodule.rank_mono hsub
    have hle2 : Module.rank F ↥(LinearMap.range T₁ ⊔ LinearMap.range T₂) ≤
        Module.rank F (LinearMap.range T₁) + Module.rank F (LinearMap.range T₂) :=
      Submodule.rank_add_le_rank_add_rank _ _
    exact (hle1.trans hle2).trans_lt (Cardinal.add_lt_of_lt haleph_V h₁ h₂)
  have hnegJ : ∀ {T : Module.End F V}, T ∈ Jcarrier → -T ∈ Jcarrier := by
    intro T hT
    change Module.rank F (LinearMap.range (-T)) < Module.rank F V
    rw [LinearMap.range_neg]
    exact hT
  have hmulLJ : ∀ {S T : Module.End F V}, T ∈ Jcarrier → S * T ∈ Jcarrier := by
    intro S T hT
    change Module.rank F (LinearMap.range (S ∘ₗ T)) < Module.rank F V
    have hle : Module.rank F (LinearMap.range (S ∘ₗ T)) ≤ Module.rank F (LinearMap.range T) := by
      have hfactor : LinearMap.range (S ∘ₗ T) = (LinearMap.range T).map S :=
        LinearMap.range_comp T S
      rw [hfactor, ← LinearMap.range_domRestrict]
      exact rank_range_le (S.domRestrict (LinearMap.range T))
    exact hle.trans_lt hT
  have hmulRJ : ∀ {T S : Module.End F V}, T ∈ Jcarrier → T * S ∈ Jcarrier := by
    intro T S hT
    change Module.rank F (LinearMap.range (T ∘ₗ S)) < Module.rank F V
    have hle : Module.rank F (LinearMap.range (T ∘ₗ S)) ≤ Module.rank F (LinearMap.range T) :=
      Submodule.rank_mono (LinearMap.range_comp_le_range S T)
    exact hle.trans_lt hT
  let J : TwoSidedIdeal (Module.End F V) :=
    TwoSidedIdeal.mk' Jcarrier h0J haddJ hnegJ hmulLJ hmulRJ
  have hJ_mem : ∀ T : Module.End F V,
      T ∈ J ↔ Module.rank F (LinearMap.range T) < Module.rank F V :=
    fun T ↦ TwoSidedIdeal.mem_mk' Jcarrier h0J haddJ hnegJ hmulLJ hmulRJ T
  have hJ_ne_top : J ≠ ⊤ := fun htop ↦ by
    have h1J : (1 : Module.End F V) ∈ J := htop ▸ TwoSidedIdeal.mem_top _
    have hlt := (hJ_mem 1).mp h1J
    rw [Module.End.one_eq_id, LinearMap.range_id, rank_top] at hlt
    exact lt_irrefl _ hlt
  have hJ_max : J.IsMaximal := by
    refine (TwoSidedIdeal.isMaximal_iff).mpr ⟨hJ_ne_top, fun I hJI ↦ ?_⟩
    obtain ⟨T, hTI, hTJ⟩ : ∃ T ∈ I, T ∉ J := by
      by_contra h; push Not at h; exact hJI.not_ge h
    have hnot_lt : ¬ Module.rank F (LinearMap.range T) < Module.rank F V :=
      fun hlt ↦ hTJ ((hJ_mem T).mpr hlt)
    have hrankT : Module.rank F (LinearMap.range T) = Module.rank F V :=
      le_antisymm (rank_range_le T) (le_of_not_gt hnot_lt)
    let bV := Module.Free.chooseBasis F V
    let bR := Module.Free.chooseBasis F (LinearMap.range T)
    have hcard_eq :
        Cardinal.mk (Module.Free.ChooseBasisIndex F V) =
          Cardinal.mk (Module.Free.ChooseBasisIndex F (LinearMap.range T)) := by
      rw [bV.mk_eq_rank'', bR.mk_eq_rank'', hrankT]
    let e : Module.Free.ChooseBasisIndex F V ≃
        Module.Free.ChooseBasisIndex F (LinearMap.range T) :=
      Classical.choice (Cardinal.eq.mp hcard_eq)
    have hw_ex : ∀ j : Module.Free.ChooseBasisIndex F (LinearMap.range T),
        ∃ w : V, T w = (bR j : V) := fun j ↦ (bR j).2
    choose w hw using hw_ex
    let Rmap : V →ₗ[F] V := bV.constr F (fun i ↦ w (e i))
    obtain ⟨q, hpq⟩ := Submodule.exists_isCompl (LinearMap.range T)
    let π := Submodule.projectionOnto (LinearMap.range T) q hpq
    let L₀ : (LinearMap.range T) →ₗ[F] V := bR.constr F (fun j ↦ bV (e.symm j))
    let Lmap : V →ₗ[F] V := L₀.comp π
    have hprod_id : Lmap * T * Rmap = 1 := by
      rw [Module.End.one_eq_id]
      apply bV.ext
      intro i
      change Lmap (T (Rmap (bV i))) = bV i
      have hR : Rmap (bV i) = w (e i) := bV.constr_basis F (fun i ↦ w (e i)) i
      have hTR : T (w (e i)) = (bR (e i) : V) := hw (e i)
      have hπ : π (bR (e i) : V) = bR (e i) := Submodule.projectionOnto_apply_left hpq (bR (e i))
      have hL₀ : L₀ (bR (e i)) = bV (e.symm (e i)) :=
        bR.constr_basis F (fun j ↦ bV (e.symm j)) (e i)
      dsimp [Lmap]
      rw [hR, hTR, hπ, hL₀, e.symm_apply_apply]
    have h1I : (1 : Module.End F V) ∈ I :=
      hprod_id ▸ I.mul_mem_right _ Rmap (I.mul_mem_left Lmap T hTI)
    exact (TwoSidedIdeal.one_mem_iff I).mp h1I
  have hQ_max : (⊥ : TwoSidedIdeal (Module.End F V ⧸ J)).IsMaximal := by
    let iso := TwoSidedIdeal.quotientOrderIsoIci J
    have hbot_eq : iso ⊥ = ⟨J, Set.mem_Ici.mpr le_rfl⟩ := Subtype.ext <| by
      rw [TwoSidedIdeal.coe_quotientOrderIsoIci_apply, TwoSidedIdeal.comap_bot_eq_ker,
        TwoSidedIdeal.Quotient.ker_mk]
    refine (TwoSidedIdeal.isMaximal_iff).mpr ⟨fun hbt ↦ hJ_ne_top ?_, fun I hI ↦ ?_⟩
    · have htop : (⟨J, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici J) = ⊤ := by
        rw [← hbot_eq, hbt, map_top]
      exact congrArg Subtype.val htop
    · have hlt_iso : ⟨J, Set.mem_Ici.mpr le_rfl⟩ < iso I := by
        rw [← hbot_eq]
        exact iso.strictMono hI
      have hJ_lt : J < (iso I).1 := hlt_iso
      have htop_iso : (iso I).1 = ⊤ := hJ_max.isCoatom.2 (iso I).1 hJ_lt
      have hI_top : iso I = ⊤ := Subtype.ext htop_iso
      rw [← map_top iso] at hI_top
      exact iso.injective hI_top
  refine ⟨Module.End F V ⧸ J, inferInstance,
    TwoSidedIdeal.isMaximal_bot_iff_isSimpleRing.mp hQ_max,
    (TwoSidedIdeal.Quotient.mkRingHom J).comp φ, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have ha_ker : φ a ∈ J := by
    change TwoSidedIdeal.Quotient.mkRingHom J (φ a) = 0 at ha
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom] at ha
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp ha
  have hlt := (hJ_mem (φ a)).mp ha_ker
  let v : ℕ × A → LinearMap.range (φ a) :=
    fun p ↦ ⟨Finsupp.single p a, Finsupp.single p 1, Finsupp.ext fun q ↦ by
      by_cases hqp : p = q
      · subst hqp; simp [φ]
      · simp [φ, hqp]⟩
  have hv_lin : LinearIndependent F v := by
    rw [linearIndependent_iff]
    intro c hc
    ext p
    have hp := congrArg (fun x : LinearMap.range (φ a) ↦ (x.1 : (ℕ × A) →₀ A) p) hc
    have hcoeff : c p • a = 0 := by
      have hsum_coe : ∀ (s : Finset (ℕ × A)) (g : ℕ × A → (ℕ × A) →₀ A),
          (∑ q ∈ s, g q) p = ∑ q ∈ s, (g q) p := fun s g ↦ by
        induction s using Finset.induction with
        | empty => simp
        | insert q s hq ih => simp [Finset.sum_insert hq, Finsupp.add_apply, ih]
      have hsum : ((Finsupp.linearCombination F v c).1 : (ℕ × A) →₀ A) p =
          ∑ q ∈ c.support, (c q • (v q).1) p := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, hsum_coe]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [Submodule.coe_smul]
      rw [ZeroMemClass.coe_zero, Finsupp.coe_zero, Pi.zero_apply] at hp
      rw [hsum] at hp
      have hp' : c p • a = 0 := by
        by_cases hpc : p ∈ c.support
        · rw [Finset.sum_eq_single p] at hp
          · simpa [v] using hp
          · intro q _ hqp
            simp [v, hqp]
          · intro hnot; exact False.elim (hnot hpc)
        · have hcp0 : c p = 0 := Finsupp.notMem_support_iff.mp hpc
          rw [hcp0, zero_smul]
      exact hp'
    by_contra hcp
    rw [Algebra.smul_def] at hcoeff
    have hunit : IsUnit (algebraMap F A (c p)) := (Ne.isUnit hcp).map (algebraMap F A)
    obtain ⟨u, hu⟩ := hunit
    have hmul0 : (algebraMap F A (c p)) * a = 0 := hcoeff
    have ha' : a = 0 := by
      calc
        a = (u⁻¹ : Aˣ) * ((u : A) * a) := by simp
        _ = (u⁻¹ : Aˣ) * (algebraMap F A (c p) * a) := by rw [hu]
        _ = 0 := by rw [hmul0, mul_zero]
    exact ha0 ha'
  have hle_rank := hv_lin.cardinal_lift_le_rank
  rw [Cardinal.lift_id, Cardinal.lift_id, ← hrankV] at hle_rank
  exact lt_irrefl _ (lt_of_le_of_lt hle_rank hlt)

end SimpleEmbedding

section RationalLocalization

/-- Equivalence relation defining the central positive-integer localization `ratLocRing S htf`. -/
def ratLocSetoid {S : Type*} [Ring S]
    (_htf : ∀ (n : ℕ), 0 < n → ∀ a : S, (n : S) * a = 0 → a = 0) : Setoid (S × PNat) where
  r x y := ((y.2 : ℕ) : S) * x.1 = ((x.2 : ℕ) : S) * y.1
  iseqv :=
    { refl _ := rfl
      symm h := h.symm
      trans {x y z} hxy hyz := by
        have hmul : ((y.2 : ℕ) : S) * (((z.2 : ℕ) : S) * x.1 - ((x.2 : ℕ) : S) * z.1) = 0 := by
          rw [mul_sub]
          have h1 : ((y.2 : ℕ) : S) * (((z.2 : ℕ) : S) * x.1) =
              ((z.2 : ℕ) : S) * (((y.2 : ℕ) : S) * x.1) := by
            rw [← mul_assoc, Nat.cast_comm (y.2 : ℕ) ((z.2 : ℕ) : S), mul_assoc]
          have h2 : ((z.2 : ℕ) : S) * (((x.2 : ℕ) : S) * y.1) =
              ((x.2 : ℕ) : S) * (((z.2 : ℕ) : S) * y.1) := by
            rw [← mul_assoc, Nat.cast_comm (z.2 : ℕ) ((x.2 : ℕ) : S), mul_assoc]
          have h3 : ((x.2 : ℕ) : S) * (((y.2 : ℕ) : S) * z.1) =
              ((y.2 : ℕ) : S) * (((x.2 : ℕ) : S) * z.1) := by
            rw [← mul_assoc, Nat.cast_comm (x.2 : ℕ) ((y.2 : ℕ) : S), mul_assoc]
          rw [h1, hxy, h2, hyz, h3, sub_self]
        exact sub_eq_zero.mp (_htf y.2 y.2.pos _ hmul) }

/-- Central positive-integer localization of a torsion-free unital ring `S`. -/
def ratLocRing (S : Type*) [Ring S]
    (htf : ∀ (n : ℕ), 0 < n → ∀ a : S, (n : S) * a = 0 → a = 0) : Type _ :=
  Quotient (ratLocSetoid htf)

private lemma natCast_mul_left_comm {S : Type*} [Ring S] (a b : ℕ) (x : S) :
    (a : S) * ((b : S) * x) = (b : S) * ((a : S) * x) := by
  rw [← mul_assoc, Nat.cast_comm a (b : S), mul_assoc]

private lemma natCast_comm_mul {S : Type*} [Ring S] (n : ℕ) (x y : S) :
    x * ((n : S) * y) = (n : S) * (x * y) := by
  rw [← mul_assoc, ← Nat.cast_comm n x, mul_assoc]

@[instance_reducible]
private def ratLocRingInst {S : Type*} [Ring S]
    (htf : ∀ (n : ℕ), 0 < n → ∀ a : S, (n : S) * a = 0 → a = 0) :
    Ring (ratLocRing S htf) :=
  let zeroLoc : ratLocRing S htf := Quotient.mk (ratLocSetoid htf) (0, 1)
  let oneLoc : ratLocRing S htf := Quotient.mk (ratLocSetoid htf) (1, 1)
  let addLoc : ratLocRing S htf → ratLocRing S htf → ratLocRing S htf :=
    Quotient.lift₂
      (fun x y : S × PNat ↦ Quotient.mk (ratLocSetoid htf)
        (((y.2 : ℕ) : S) * x.1 + ((x.2 : ℕ) : S) * y.1, x.2 * y.2))
      fun x₁ y₁ x₂ y₂ hx hy ↦ Quotient.sound <| by
        change (((x₂.2 * y₂.2 : PNat) : ℕ) : S) * (((y₁.2 : ℕ) : S) * x₁.1 +
              ((x₁.2 : ℕ) : S) * y₁.1) =
            (((x₁.2 * y₁.2 : PNat) : ℕ) : S) * (((y₂.2 : ℕ) : S) * x₂.1 +
              ((x₂.2 : ℕ) : S) * y₂.1)
        have hrel₁ : ((x₂.2 : ℕ) : S) * x₁.1 = ((x₁.2 : ℕ) : S) * x₂.1 := hx
        have hrel₂ : ((y₂.2 : ℕ) : S) * y₁.1 = ((y₁.2 : ℕ) : S) * y₂.1 := hy
        simp only [PNat.mul_coe, Nat.cast_mul, mul_add]
        have t1 : ((x₂.2 : ℕ) : S) * ((y₂.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * x₁.1) =
            ((x₁.2 : ℕ) : S) * ((y₁.2 : ℕ) : S) * (((y₂.2 : ℕ) : S) * x₂.1) := by
          calc
            ((x₂.2 : ℕ) : S) * ((y₂.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * x₁.1)
              = ((x₂.2 : ℕ) : S) * (((y₂.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * x₁.1)) := mul_assoc _ _ _
            _ = ((y₂.2 : ℕ) : S) * (((x₂.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * x₁.1)) :=
                natCast_mul_left_comm _ _ _
            _ = ((y₂.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * (((x₂.2 : ℕ) : S) * x₁.1)) :=
                congrArg (((y₂.2 : ℕ) : S) * ·) (natCast_mul_left_comm _ _ _)
            _ = ((y₂.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * (((x₁.2 : ℕ) : S) * x₂.1)) := by
                rw [hrel₁]
            _ = ((y₂.2 : ℕ) : S) * (((x₁.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * x₂.1)) :=
                congrArg (((y₂.2 : ℕ) : S) * ·) (natCast_mul_left_comm _ _ _)
            _ = ((x₁.2 : ℕ) : S) * (((y₂.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * x₂.1)) :=
                natCast_mul_left_comm _ _ _
            _ = ((x₁.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * (((y₂.2 : ℕ) : S) * x₂.1)) :=
                congrArg (((x₁.2 : ℕ) : S) * ·) (natCast_mul_left_comm _ _ _)
            _ = ((x₁.2 : ℕ) : S) * ((y₁.2 : ℕ) : S) * (((y₂.2 : ℕ) : S) * x₂.1) :=
                (mul_assoc _ _ _).symm
        have t2 : ((x₂.2 : ℕ) : S) * ((y₂.2 : ℕ) : S) * (((x₁.2 : ℕ) : S) * y₁.1) =
            ((x₁.2 : ℕ) : S) * ((y₁.2 : ℕ) : S) * (((x₂.2 : ℕ) : S) * y₂.1) := by
          calc
            ((x₂.2 : ℕ) : S) * ((y₂.2 : ℕ) : S) * (((x₁.2 : ℕ) : S) * y₁.1)
              = ((x₂.2 : ℕ) : S) * (((y₂.2 : ℕ) : S) * (((x₁.2 : ℕ) : S) * y₁.1)) := mul_assoc _ _ _
            _ = ((x₂.2 : ℕ) : S) * (((x₁.2 : ℕ) : S) * (((y₂.2 : ℕ) : S) * y₁.1)) :=
                congrArg (((x₂.2 : ℕ) : S) * ·) (natCast_mul_left_comm _ _ _)
            _ = ((x₂.2 : ℕ) : S) * (((x₁.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * y₂.1)) := by
                rw [hrel₂]
            _ = ((x₁.2 : ℕ) : S) * (((x₂.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * y₂.1)) :=
                natCast_mul_left_comm _ _ _
            _ = ((x₁.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * (((x₂.2 : ℕ) : S) * y₂.1)) :=
                congrArg (((x₁.2 : ℕ) : S) * ·) (natCast_mul_left_comm _ _ _)
            _ = ((x₁.2 : ℕ) : S) * ((y₁.2 : ℕ) : S) * (((x₂.2 : ℕ) : S) * y₂.1) :=
                (mul_assoc _ _ _).symm
        rw [t1, t2]
  let negLoc : ratLocRing S htf → ratLocRing S htf :=
    Quotient.lift (fun x : S × PNat ↦ Quotient.mk (ratLocSetoid htf) (-x.1, x.2)) fun x y h ↦
      Quotient.sound <| by
        change ((y.2 : ℕ) : S) * (-x.1) = ((x.2 : ℕ) : S) * (-y.1)
        rw [mul_neg, mul_neg, h]
  let mulLoc : ratLocRing S htf → ratLocRing S htf → ratLocRing S htf :=
    Quotient.lift₂
      (fun x y : S × PNat ↦ Quotient.mk (ratLocSetoid htf) (x.1 * y.1, x.2 * y.2))
      fun x₁ y₁ x₂ y₂ hx hy ↦ Quotient.sound <| by
        change (((x₂.2 * y₂.2 : PNat) : ℕ) : S) * (x₁.1 * y₁.1) =
            (((x₁.2 * y₁.2 : PNat) : ℕ) : S) * (x₂.1 * y₂.1)
        have hrel₁ : ((x₂.2 : ℕ) : S) * x₁.1 = ((x₁.2 : ℕ) : S) * x₂.1 := hx
        have hrel₂ : ((y₂.2 : ℕ) : S) * y₁.1 = ((y₁.2 : ℕ) : S) * y₂.1 := hy
        simp only [PNat.mul_coe, Nat.cast_mul]
        calc
          ((x₂.2 : ℕ) : S) * ((y₂.2 : ℕ) : S) * (x₁.1 * y₁.1)
            = ((x₂.2 : ℕ) : S) * (((y₂.2 : ℕ) : S) * x₁.1 * y₁.1) := by simp only [mul_assoc]
          _ = ((x₂.2 : ℕ) : S) * (x₁.1 * ((y₂.2 : ℕ) : S) * y₁.1) := by
              rw [Nat.cast_comm (y₂.2 : ℕ) x₁.1]
          _ = (((x₂.2 : ℕ) : S) * x₁.1) * (((y₂.2 : ℕ) : S) * y₁.1) := by simp only [mul_assoc]
          _ = (((x₁.2 : ℕ) : S) * x₂.1) * (((y₁.2 : ℕ) : S) * y₂.1) := by rw [hrel₁, hrel₂]
          _ = ((x₁.2 : ℕ) : S) * (x₂.1 * ((y₁.2 : ℕ) : S) * y₂.1) := by simp only [mul_assoc]
          _ = ((x₁.2 : ℕ) : S) * (((y₁.2 : ℕ) : S) * x₂.1 * y₂.1) := by
              rw [← Nat.cast_comm (y₁.2 : ℕ) x₂.1]
          _ = ((x₁.2 : ℕ) : S) * ((y₁.2 : ℕ) : S) * (x₂.1 * y₂.1) := by simp only [mul_assoc]
  { zero := zeroLoc
    one := oneLoc
    add := addLoc
    neg := negLoc
    mul := mulLoc
    add_assoc := fun x y z ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
      rcases Quotient.exists_rep z with ⟨⟨c, k⟩, rfl⟩
      refine Quotient.sound ?_
      change (((m * (n * k) : PNat) : ℕ) : S) *
            (((k : ℕ) : S) * (((n : ℕ) : S) * a + ((m : ℕ) : S) * b) +
              (((m * n : PNat) : ℕ) : S) * c) =
          (((m * n * k : PNat) : ℕ) : S) *
            ((((n * k : PNat) : ℕ) : S) * a +
              ((m : ℕ) : S) * (((k : ℕ) : S) * b + ((n : ℕ) : S) * c))
      rw [mul_assoc m n k]
      congr 1
      simp only [PNat.mul_coe, mul_add, ← mul_assoc, ← Nat.cast_mul]
      rw [Nat.mul_comm (k : ℕ) n, Nat.mul_comm (k : ℕ) m, add_assoc]
    zero_add := fun x ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      refine Quotient.sound ?_
      change ((m : ℕ) : S) * (((m : ℕ) : S) * 0 + (((1 : PNat) : ℕ) : S) * a) =
          (((1 * m : PNat) : ℕ) : S) * a
      simp [one_mul]
    add_zero := fun x ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      refine Quotient.sound ?_
      change ((m : ℕ) : S) * ((((1 : PNat) : ℕ) : S) * a + ((m : ℕ) : S) * 0) =
          (((m * 1 : PNat) : ℕ) : S) * a
      simp [mul_one]
    neg_add_cancel := fun x ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      refine Quotient.sound ?_
      change (((1 : PNat) : ℕ) : S) * (((m : ℕ) : S) * (-a) + ((m : ℕ) : S) * a) =
          (((m * m : PNat) : ℕ) : S) * 0
      simp [mul_neg]
    add_comm := fun x y ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
      refine Quotient.sound ?_
      change (((n * m : PNat) : ℕ) : S) * (((n : ℕ) : S) * a + ((m : ℕ) : S) * b) =
          (((m * n : PNat) : ℕ) : S) * (((m : ℕ) : S) * b + ((n : ℕ) : S) * a)
      rw [mul_comm n m, add_comm]
    nsmul := @nsmulRec _ ⟨zeroLoc⟩ ⟨addLoc⟩
    zsmul := @zsmulRec _ ⟨zeroLoc⟩ ⟨addLoc⟩ ⟨negLoc⟩ (@nsmulRec _ ⟨zeroLoc⟩ ⟨addLoc⟩)
    mul_assoc := fun x y z ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
      rcases Quotient.exists_rep z with ⟨⟨c, k⟩, rfl⟩
      refine Quotient.sound ?_
      change (((m * (n * k) : PNat) : ℕ) : S) * (a * b * c) =
          (((m * n * k : PNat) : ℕ) : S) * (a * (b * c))
      rw [mul_assoc m n k, mul_assoc a b c]
    zero_mul := fun x ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      refine Quotient.sound ?_
      change (((1 : PNat) : ℕ) : S) * (0 * a) = (((1 * m : PNat) : ℕ) : S) * 0
      simp
    mul_zero := fun x ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      refine Quotient.sound ?_
      change (((1 : PNat) : ℕ) : S) * (a * 0) = (((m * 1 : PNat) : ℕ) : S) * 0
      simp
    one_mul := fun x ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      refine Quotient.sound ?_
      change ((m : ℕ) : S) * (1 * a) = (((1 * m : PNat) : ℕ) : S) * a
      simp
    mul_one := fun x ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      refine Quotient.sound ?_
      change ((m : ℕ) : S) * (a * 1) = (((m * 1 : PNat) : ℕ) : S) * a
      simp
    left_distrib := fun x y z ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
      rcases Quotient.exists_rep z with ⟨⟨c, k⟩, rfl⟩
      refine Quotient.sound ?_
      change (((m * n * (m * k) : PNat) : ℕ) : S) *
            (a * (((k : ℕ) : S) * b + ((n : ℕ) : S) * c)) =
          (((m * (n * k) : PNat) : ℕ) : S) *
            ((((m * k : PNat) : ℕ) : S) * (a * b) + (((m * n : PNat) : ℕ) : S) * (a * c))
      rw [mul_add, mul_add, mul_add]
      congr 1
      · calc
          (((m * n * (m * k) : PNat) : ℕ) : S) * (a * (((k : ℕ) : S) * b))
            = (((m * n * (m * k) : PNat) : ℕ) : S) * (((k : ℕ) : S) * (a * b)) := by
                rw [natCast_comm_mul]
          _ = ((((m * n * (m * k) : PNat) : ℕ) * (k : ℕ) : ℕ) : S) * (a * b) := by
                rw [← mul_assoc, ← Nat.cast_mul]
          _ = ((((m * (n * k) : PNat) : ℕ) * ((m * k : PNat) : ℕ) : ℕ) : S) * (a * b) := by
                rw [show ((m * n * (m * k) : PNat) : ℕ) * (k : ℕ) =
                    ((m * (n * k) : PNat) : ℕ) * ((m * k : PNat) : ℕ) by
                  simp only [PNat.mul_coe]; ring]
          _ = (((m * (n * k) : PNat) : ℕ) : S) * ((((m * k : PNat) : ℕ) : S) * (a * b)) := by
                rw [Nat.cast_mul, mul_assoc]
      · calc
          (((m * n * (m * k) : PNat) : ℕ) : S) * (a * (((n : ℕ) : S) * c))
            = (((m * n * (m * k) : PNat) : ℕ) : S) * (((n : ℕ) : S) * (a * c)) := by
                rw [natCast_comm_mul]
          _ = ((((m * n * (m * k) : PNat) : ℕ) * (n : ℕ) : ℕ) : S) * (a * c) := by
                rw [← mul_assoc, ← Nat.cast_mul]
          _ = ((((m * (n * k) : PNat) : ℕ) * ((m * n : PNat) : ℕ) : ℕ) : S) * (a * c) := by
                rw [show ((m * n * (m * k) : PNat) : ℕ) * (n : ℕ) =
                    ((m * (n * k) : PNat) : ℕ) * ((m * n : PNat) : ℕ) by
                  simp only [PNat.mul_coe]; ring]
          _ = (((m * (n * k) : PNat) : ℕ) : S) * ((((m * n : PNat) : ℕ) : S) * (a * c)) := by
                rw [Nat.cast_mul, mul_assoc]
    right_distrib := fun x y z ↦ by
      rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
      rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
      rcases Quotient.exists_rep z with ⟨⟨c, k⟩, rfl⟩
      refine Quotient.sound ?_
      change (((m * k * (n * k) : PNat) : ℕ) : S) *
            ((((n : ℕ) : S) * a + ((m : ℕ) : S) * b) * c) =
          ((((m * n) * k : PNat) : ℕ) : S) *
            ((((n * k : PNat) : ℕ) : S) * (a * c) + (((m * k : PNat) : ℕ) : S) * (b * c))
      rw [add_mul, mul_add, mul_add]
      congr 1
      · calc
          (((m * k * (n * k) : PNat) : ℕ) : S) * (((n : ℕ) : S) * a * c)
            = (((m * k * (n * k) : PNat) : ℕ) : S) * (((n : ℕ) : S) * (a * c)) := by
                rw [mul_assoc ((n : ℕ) : S) a c]
          _ = ((((m * k * (n * k) : PNat) : ℕ) * (n : ℕ) : ℕ) : S) * (a * c) := by
                rw [← mul_assoc, ← Nat.cast_mul]
          _ = ((((m * n * k : PNat) : ℕ) * ((n * k : PNat) : ℕ) : ℕ) : S) * (a * c) := by
                rw [show ((m * k * (n * k) : PNat) : ℕ) * (n : ℕ) =
                    ((m * n * k : PNat) : ℕ) * ((n * k : PNat) : ℕ) by
                  simp only [PNat.mul_coe]; ring]
          _ = (((m * n * k : PNat) : ℕ) : S) * ((((n * k : PNat) : ℕ) : S) * (a * c)) := by
                rw [Nat.cast_mul, mul_assoc]
      · calc
          (((m * k * (n * k) : PNat) : ℕ) : S) * (((m : ℕ) : S) * b * c)
            = (((m * k * (n * k) : PNat) : ℕ) : S) * (((m : ℕ) : S) * (b * c)) := by
                rw [mul_assoc ((m : ℕ) : S) b c]
          _ = ((((m * k * (n * k) : PNat) : ℕ) * (m : ℕ) : ℕ) : S) * (b * c) := by
                rw [← mul_assoc, ← Nat.cast_mul]
          _ = ((((m * n * k : PNat) : ℕ) * ((m * k : PNat) : ℕ) : ℕ) : S) * (b * c) := by
                rw [show ((m * k * (n * k) : PNat) : ℕ) * (m : ℕ) =
                    ((m * n * k : PNat) : ℕ) * ((m * k : PNat) : ℕ) by
                  simp only [PNat.mul_coe]; ring]
          _ = (((m * n * k : PNat) : ℕ) : S) * ((((m * k : PNat) : ℕ) : S) * (b * c)) := by
                rw [Nat.cast_mul, mul_assoc] }

private def ratDen (q : ℚ) : PNat := ⟨q.den, q.den_pos⟩

@[simp] private lemma ratDen_coe (q : ℚ) : (ratDen q : ℕ) = q.den := rfl

private lemma exists_injective_rat_algebra_of_torsionFree.{u} {S : Type u} [Ring S] [Nontrivial S]
    (htf : ∀ (n : ℕ), 0 < n → ∀ a : S, (n : S) * a = 0 → a = 0) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra ℚ A),
      Nontrivial A ∧ ∃ f : S →+* A, Function.Injective f := by
  let _ : Ring (ratLocRing S htf) := ratLocRingInst htf
  let ι : S →+* ratLocRing S htf :=
    { toFun := fun a ↦ Quotient.mk (ratLocSetoid htf) (a, 1)
      map_one' := rfl
      map_mul' := fun a b ↦ rfl
      map_zero' := rfl
      map_add' := fun a b ↦ Quotient.sound <| by
        change (((1 * 1 : PNat) : ℕ) : S) * (a + b) =
            ((1 : ℕ) : S) * (((1 : ℕ) : S) * a + ((1 : ℕ) : S) * b)
        simp }
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hrel := Quotient.exact ha
    change ((1 : ℕ) : S) * a = ((1 : ℕ) : S) * 0 at hrel
    simpa using hrel
  let ratMap : ℚ →+* ratLocRing S htf :=
    { toFun := fun q ↦ Quotient.mk (ratLocSetoid htf) ((q.num : S), ratDen q)
      map_one' := Quotient.sound <| by
        change (((1 : PNat) : ℕ) : S) * ((1 : ℚ).num : S) = ((ratDen 1 : ℕ) : S) * 1
        simp
      map_zero' := Quotient.sound <| by
        change (((1 : PNat) : ℕ) : S) * ((0 : ℚ).num : S) = ((ratDen 0 : ℕ) : S) * 0
        simp
      map_add' := fun q₁ q₂ ↦ Quotient.sound <| by
        change (((ratDen q₁ * ratDen q₂ : PNat) : ℕ) : S) * ((q₁ + q₂).num : S) =
            ((ratDen (q₁ + q₂) : ℕ) : S) *
              (((ratDen q₂ : ℕ) : S) * (q₁.num : S) + ((ratDen q₁ : ℕ) : S) * (q₂.num : S))
        have hq : ((q₁ + q₂).num : ℚ) * ((q₁.den * q₂.den : ℕ) : ℚ) =
            ((q₁.num : ℚ) * (q₂.den : ℚ) + (q₂.num : ℚ) * (q₁.den : ℚ)) *
              ((q₁ + q₂).den : ℚ) := by
          have h1 := Rat.mul_den_eq_num q₁
          have h2 := Rat.mul_den_eq_num q₂
          have h12 := Rat.mul_den_eq_num (q₁ + q₂)
          calc
            ((q₁ + q₂).num : ℚ) * ((q₁.den * q₂.den : ℕ) : ℚ)
              = ((q₁ + q₂) * ((q₁ + q₂).den : ℚ)) * (q₁.den * q₂.den) := by
                rw [h12]; push_cast; rfl
            _ = (q₁ * q₁.den * q₂.den + q₂ * q₂.den * q₁.den) * (q₁ + q₂).den := by ring
            _ = ((q₁.num : ℚ) * (q₂.den : ℚ) + (q₂.num : ℚ) * (q₁.den : ℚ)) *
                  ((q₁ + q₂).den : ℚ) := by rw [h1, h2]
        have hz : ((q₁ + q₂).num : ℤ) * ((q₁.den * q₂.den : ℕ) : ℤ) =
            ((q₁.num : ℤ) * (q₂.den : ℤ) + (q₂.num : ℤ) * (q₁.den : ℤ)) *
              ((q₁ + q₂).den : ℤ) := by
          exact_mod_cast hq
        have hs := congrArg (Int.cast : ℤ → S) hz
        simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hs
        rw [PNat.mul_coe, ratDen_coe, ratDen_coe, ratDen_coe,
          Nat.cast_comm (q₁.den * q₂.den) ((q₁ + q₂).num : S), hs,
          ← Nat.cast_comm (q₁ + q₂).den _, mul_add, mul_add]
        congr 1
        · congr 1; exact (Nat.cast_comm q₂.den (q₁.num : S)).symm
        · congr 1; exact (Nat.cast_comm q₁.den (q₂.num : S)).symm
      map_mul' := fun q₁ q₂ ↦ Quotient.sound <| by
        change (((ratDen q₁ * ratDen q₂ : PNat) : ℕ) : S) * ((q₁ * q₂).num : S) =
            ((ratDen (q₁ * q₂) : ℕ) : S) * ((q₁.num : S) * (q₂.num : S))
        have hq : ((q₁ * q₂).num : ℚ) * ((q₁.den * q₂.den : ℕ) : ℚ) =
            ((q₁.num : ℚ) * (q₂.num : ℚ)) * ((q₁ * q₂).den : ℚ) := by
          have h1 := Rat.mul_den_eq_num q₁
          have h2 := Rat.mul_den_eq_num q₂
          have h12 := Rat.mul_den_eq_num (q₁ * q₂)
          calc
            ((q₁ * q₂).num : ℚ) * ((q₁.den * q₂.den : ℕ) : ℚ)
              = ((q₁ * q₂) * ((q₁ * q₂).den : ℚ)) * (q₁.den * q₂.den) := by
                rw [h12]; push_cast; rfl
            _ = ((q₁ * q₁.den) * (q₂ * q₂.den)) * (q₁ * q₂).den := by ring
            _ = ((q₁.num : ℚ) * (q₂.num : ℚ)) * ((q₁ * q₂).den : ℚ) := by rw [h1, h2]
        have hz : ((q₁ * q₂).num : ℤ) * ((q₁.den * q₂.den : ℕ) : ℤ) =
            ((q₁.num : ℤ) * (q₂.num : ℤ)) * ((q₁ * q₂).den : ℤ) := by
          exact_mod_cast hq
        have hs := congrArg (Int.cast : ℤ → S) hz
        simp only [Int.cast_mul, Int.cast_natCast] at hs
        rw [PNat.mul_coe, ratDen_coe, ratDen_coe, ratDen_coe,
          Nat.cast_comm (q₁.den * q₂.den) ((q₁ * q₂).num : S), hs,
          ← Nat.cast_comm (q₁ * q₂).den _] }
  have hcomm : ∀ q : ℚ, ∀ x : ratLocRing S htf, ratMap q * x = x * ratMap q := fun q x ↦ by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    refine Quotient.sound ?_
    change (((m * ratDen q : PNat) : ℕ) : S) * ((q.num : S) * a) =
        (((ratDen q * m : PNat) : ℕ) : S) * (a * (q.num : S))
    rw [mul_comm m (ratDen q), Int.cast_comm q.num a]
  let algRat : Algebra ℚ (ratLocRing S htf) := RingHom.toAlgebra' ratMap hcomm
  have hnt : Nontrivial (ratLocRing S htf) := ⟨⟨ι 1, ι 0, fun h ↦ one_ne_zero (hι_inj h)⟩⟩
  exact ⟨ratLocRing S htf, inferInstance, algRat, hnt, ι, hι_inj⟩

end RationalLocalization

section SubdirectlyIrreducibleEmbedding

open PaperLib

private lemma pow_mem_ideal_pow {R : Type*} [Ring R] {I : TwoSidedIdeal R} {a : R} (ha : a ∈ I) :
    ∀ k : ℕ, a ^ k ∈ I ^ k
  | 0 => by rw [pow_zero, TwoSidedIdeal.one_eq_top]; trivial
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact TwoSidedIdeal.mul_mem_mul (pow_mem_ideal_pow ha k) ha

/-- Every subdirectly irreducible unital pseudo BL-ring `(S : Type u)` embeds injectively into a
special primary ring `(Q : Type u)` (`IsSpecialPrimaryRing Q`). -/
theorem exists_injective_specialPrimary_of_subdirectlyIrreducible.{u} {S : Type u} [Ring S]
    (hpbl : IsPseudoBLRing S) (hsi : IsSubdirectlyIrreducibleRing S) :
    ∃ (Q : Type u) (_ : Ring Q),
      IsSpecialPrimaryRing Q ∧ ∃ f : S →+* Q, Function.Injective f := by
  classical
  obtain ⟨M, hM0, hMle⟩ := hsi
  have hntS : Nontrivial S := by
    obtain ⟨m, hmM, hm0⟩ : ∃ m ∈ M, m ≠ 0 := by
      by_contra h; push Not at h
      exact hM0 (TwoSidedIdeal.ext fun x ↦ ⟨fun hx ↦ (TwoSidedIdeal.mem_bot S).mpr (h x hx),
        fun hx ↦ (TwoSidedIdeal.mem_bot S).mp hx ▸ M.zero_mem⟩)
    exact ⟨⟨m, 0, hm0⟩⟩
  let torCarrier : Set S := {a : S | ∃ n : ℕ, 0 < n ∧ (n : S) * a = 0}
  have h0T : (0 : S) ∈ torCarrier := ⟨1, Nat.one_pos, mul_zero _⟩
  have haddT : ∀ {a b : S}, a ∈ torCarrier → b ∈ torCarrier → a + b ∈ torCarrier := by
    rintro a b ⟨n, hn, hna⟩ ⟨m, hm, hmb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    push_cast
    rw [mul_add, mul_assoc (n : S) (m : S) a, natCast_mul_left_comm n m a, hna, mul_zero,
      zero_add, mul_assoc (n : S) (m : S) b, hmb, mul_zero]
  have hnegT : ∀ {a : S}, a ∈ torCarrier → -a ∈ torCarrier := by
    rintro a ⟨n, hn, hna⟩
    exact ⟨n, hn, by rw [mul_neg, hna, neg_zero]⟩
  have hmulLT : ∀ {r a : S}, a ∈ torCarrier → r * a ∈ torCarrier := by
    rintro r a ⟨n, hn, hna⟩
    exact ⟨n, hn, by rw [← mul_assoc, Nat.cast_comm, mul_assoc, hna, mul_zero]⟩
  have hmulRT : ∀ {a r : S}, a ∈ torCarrier → a * r ∈ torCarrier := by
    rintro a r ⟨n, hn, hna⟩
    exact ⟨n, hn, by rw [← mul_assoc, hna, zero_mul]⟩
  let Ttor : TwoSidedIdeal S := TwoSidedIdeal.mk' torCarrier h0T haddT hnegT hmulLT hmulRT
  have hTtor_mem : ∀ a : S, a ∈ Ttor ↔ ∃ n : ℕ, 0 < n ∧ (n : S) * a = 0 := fun a ↦
    TwoSidedIdeal.mem_mk' torCarrier h0T haddT hnegT hmulLT hmulRT a
  by_cases hT : Ttor = ⊥
  · have htf : ∀ (n : ℕ), 0 < n → ∀ a : S, (n : S) * a = 0 → a = 0 := fun n hn a hna ↦ by
      have ha : a ∈ Ttor := (hTtor_mem a).mpr ⟨n, hn, hna⟩
      rwa [hT, TwoSidedIdeal.mem_bot] at ha
    obtain ⟨A, _, _, _, g, hg⟩ := exists_injective_rat_algebra_of_torsionFree.{u} htf
    obtain ⟨Q, _, hsimple, h, hh⟩ := exists_injective_simple_of_algebra.{u, 0} (F := ℚ) (A := A)
    exact ⟨Q, inferInstance, isSpecialPrimaryRing_of_isSimpleRing hsimple, h.comp g, hh.comp hg⟩
  · have hMT : M ≤ Ttor := hMle Ttor hT
    obtain ⟨x₀, hx₀M, hx₀0⟩ : ∃ x₀ ∈ M, x₀ ≠ 0 := by
      by_contra h; push Not at h
      exact hM0 (TwoSidedIdeal.ext fun x ↦ ⟨fun hx ↦ (TwoSidedIdeal.mem_bot S).mpr (h x hx),
        fun hx ↦ (TwoSidedIdeal.mem_bot S).mp hx ▸ M.zero_mem⟩)
    obtain ⟨n₀, hn₀, hn₀x⟩ := (hTtor_mem x₀).mp (hMT hx₀M)
    let Ppred : ℕ → Prop := fun n ↦ 0 < n ∧ ∃ m ∈ M, m ≠ 0 ∧ (n : S) * m = 0
    have hex_p : ∃ n, Ppred n := ⟨n₀, hn₀, x₀, hx₀M, hx₀0, hn₀x⟩
    let p : ℕ := Nat.find hex_p
    have hp_spec : 0 < p ∧ ∃ m ∈ M, m ≠ 0 ∧ (p : S) * m = 0 := Nat.find_spec hex_p
    obtain ⟨hp_pos, m₀, hm₀M, hm₀0, hm₀p⟩ := hp_spec
    have hp_prime : Nat.Prime p := by
      refine Nat.prime_def.mpr ⟨?_, fun d hd_pos ↦ ?_⟩
      · by_contra hle1
        have hp1 : p = 1 := by omega
        rw [hp1, Nat.cast_one, one_mul] at hm₀p
        exact hm₀0 hm₀p
      · obtain ⟨b, hpb⟩ := hd_pos
        have hd_pos' : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
          rw [hd0, zero_mul] at hpb
          exact absurd (hpb ▸ hp_pos) (lt_irrefl 0)
        have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
          rw [hb0, mul_zero] at hpb
          exact absurd (hpb ▸ hp_pos) (lt_irrefl 0)
        by_cases hd1 : d = 1
        · exact Or.inl hd1
        · by_cases hb1 : b = 1
          · exact Or.inr (by rw [hpb, hb1, mul_one])
          · exfalso
            by_cases hbm : (b : S) * m₀ = 0
            · have hblt : b < p := hpb ▸ (calc
                b = 1 * b := (one_mul b).symm
                _ < d * b := Nat.mul_lt_mul_of_pos_right (by omega) hb_pos)
              exact Nat.find_min hex_p hblt ⟨hb_pos, m₀, hm₀M, hm₀0, hbm⟩
            · have hbmM : (b : S) * m₀ ∈ M := M.mul_mem_left (b : S) m₀ hm₀M
              have hd_eq : ((d : ℕ) : S) * ((b : S) * m₀) = 0 := by
                rw [← mul_assoc, ← Nat.cast_mul, ← hpb]
                exact hm₀p
              have hd_lt : d < p := hpb ▸ (calc
                d = d * 1 := (mul_one d).symm
                _ < d * b := Nat.mul_lt_mul_of_pos_left (by omega) hd_pos')
              exact Nat.find_min hex_p hd_lt ⟨hd_pos', (b : S) * m₀, hbmM, hbm, hd_eq⟩
    by_cases hp0 : (p : S) = 0
    · have hchar : CharP S p := CharP.mk (R := S) (p := p) fun n ↦ by
        refine ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩
        by_contra hndvd
        let r : ℕ := n % p
        have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0))
        have hr_lt : r < p := Nat.mod_lt n hp_pos
        have hr_zero : (r : S) = 0 := by
          have hdiv : n = p * (n / p) + r := (Nat.div_add_mod n p).symm
          have hcast := congrArg (Nat.cast : ℕ → S) hdiv
          push_cast at hcast
          rw [hp0, zero_mul, zero_add] at hcast
          rw [← hcast, hn]
        exact Nat.find_min hex_p hr_lt ⟨hr_pos, m₀, hm₀M, hm₀0, by rw [hr_zero, zero_mul]⟩
      have : Fact (Nat.Prime p) := ⟨hp_prime⟩
      have : CharP S p := hchar
      let _ : Algebra (ZMod p) S := ZMod.algebra' S p dvd_rfl
      obtain ⟨Q, _, hsimple, f, hf⟩ :=
        exists_injective_simple_of_algebra.{u, 0} (F := ZMod p) (A := S)
      exact ⟨Q, inferInstance, isSpecialPrimaryRing_of_isSimpleRing hsimple, f, hf⟩
    · let q1Carrier : Set S := {y : S | (p : S) * y = 0}
      let Q₁ : TwoSidedIdeal S := TwoSidedIdeal.mk' q1Carrier (mul_zero _)
        (fun hx hy ↦ by change (p : S) * (_ + _) = 0; rw [mul_add, hx, hy, add_zero])
        (fun hx ↦ by change (p : S) * (-_) = 0; rw [mul_neg, hx, neg_zero])
        (fun {r x} hx ↦ by
          change (p : S) * (r * x) = 0
          rw [← mul_assoc, Nat.cast_comm, mul_assoc, hx, mul_zero])
        (fun {x r} hx ↦ by
          change (p : S) * (x * r) = 0
          rw [← mul_assoc, hx, zero_mul])
      have hQ₁_ne : Q₁ ≠ ⊥ := fun hbot ↦ hm₀0 <| by
        have hm0_mem : m₀ ∈ Q₁ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ m₀).mpr hm₀p
        rwa [hbot, TwoSidedIdeal.mem_bot] at hm0_mem
      have hMQ₁ : M ≤ Q₁ := hMle Q₁ hQ₁_ne
      have hp_annM : (p : S) ∈ annihilatorL M := mem_annihilatorL_iff.mpr fun y hy ↦
        (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y).mp (hMQ₁ hy)
      let _ : PseudoBLAlgebra (TwoSidedIdeal S) := pseudoBLAlgebraOfIsPseudoBLRing S hpbl
      have hmon : PseudoBLAlgebra.HasMonolith (TwoSidedIdeal S) M := ⟨hM0, hMle⟩
      have hsup : ∀ T : Set (TwoSidedIdeal S), ∃ s : TwoSidedIdeal S,
          (∀ x ∈ T, x ≤ s) ∧ ∀ z : TwoSidedIdeal S, (∀ x ∈ T, x ≤ z) → s ≤ z :=
        fun T ↦ ⟨sSup T, fun _ hx ↦ le_sSup hx, fun _ hz ↦ sSup_le hz⟩
      have hfin := hmon.finite_annihilatorSetL hsup
      have hpow_negL := hmon.exists_negL_pow_eq_zero hsup
      obtain ⟨N, hN⟩ := hpow_negL
      have hp_powN : (p ^ N : S) = 0 := by
        have hmem : (p : S) ^ N ∈ annihilatorL M ^ N := pow_mem_ideal_pow hp_annM N
        have hpow_eq : annihilatorL M ^ N = ⊥ := hN
        rw [hpow_eq, TwoSidedIdeal.mem_bot] at hmem
        simpa only [← Nat.cast_pow] using hmem
      have hex_k : ∃ k : ℕ, 1 ≤ k ∧ (p ^ k : S) = 0 := ⟨N, by
        by_contra hlt1
        have hN0 : N = 0 := by omega
        rw [hN0, pow_zero] at hp_powN
        exact one_ne_zero hp_powN, hp_powN⟩
      let k : ℕ := Nat.find hex_k
      have hk_spec : 1 ≤ k ∧ (p ^ k : S) = 0 := Nat.find_spec hex_k
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt2
        have hk1 : k = 1 := by omega
        have hp1 := hk_spec.2
        rw [hk1, pow_one] at hp1
        exact hp0 hp1
      have hpk1_ne : (p ^ (k - 1) : S) ≠ 0 := fun h0 ↦
        Nat.find_min hex_k (by omega) ⟨by omega, h0⟩
      let P₁ : TwoSidedIdeal S := TwoSidedIdeal.span {(p : S)}
      have hP₁_mem : ∀ z ∈ P₁, ∃ r : S, z = r * (p : S) := by
        intro z hz
        let P₁C : TwoSidedIdeal S := TwoSidedIdeal.mk' {w : S | ∃ r : S, w = r * (p : S)}
          ⟨0, (zero_mul _).symm⟩
          (fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by rw [hr₁, hr₂, add_mul]⟩)
          (fun ⟨r, hr⟩ ↦ ⟨-r, by rw [hr, neg_mul]⟩)
          (fun {u _} ⟨r, hr⟩ ↦ ⟨u * r, by rw [hr, mul_assoc]⟩)
          (fun {_ u} ⟨r, hr⟩ ↦ ⟨r * u, by rw [hr, mul_assoc, Nat.cast_comm p u, ← mul_assoc]⟩)
        have hsub : P₁ ≤ P₁C := TwoSidedIdeal.span_le.mpr
          (Set.singleton_subset_iff.mpr ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (p : S)).mpr
            ⟨1, (one_mul _).symm⟩))
        exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z).mp (hsub hz)
      have hM_annP₁ : M ≤ annihilatorL P₁ := by
        intro m hmM
        rw [mem_annihilatorL_iff]
        intro z hzP₁
        obtain ⟨r, rfl⟩ := hP₁_mem z hzP₁
        have hmrM : m * r ∈ M := M.mul_mem_right m r hmM
        have hmrQ : (p : S) * (m * r) = 0 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hMQ₁ hmrM)
        calc
          m * (r * (p : S)) = m * ((p : S) * r) := by rw [Nat.cast_comm p r]
          _ = m * (p : S) * r := (mul_assoc _ _ _).symm
          _ = (p : S) * m * r := by rw [Nat.cast_comm p m]
          _ = (p : S) * (m * r) := mul_assoc _ _ _
          _ = 0 := hmrQ
      have hP₁_ann : P₁ ∈ PseudoBLAlgebra.annihilatorSetL (TwoSidedIdeal S) := by
        rcases hmon.mem_annihilatorSetL_or_mem_denseSetL hsup P₁ with hA | hD
        · exact hA
        · exfalso
          have hann0 : annihilatorL P₁ = ⊥ := hD
          exact hM0 (le_bot_iff.mp (hM_annP₁.trans_eq hann0))
      have hP₁_ne_top : P₁ ≠ ⊤ := fun htop ↦ hpk1_ne <| by
        have h1P₁ : (1 : S) ∈ P₁ := htop ▸ TwoSidedIdeal.mem_top _
        obtain ⟨r, hr⟩ := hP₁_mem 1 h1P₁
        calc
          (p : S) ^ (k - 1) = ((p ^ (k - 1) : ℕ) : S) * 1 := by rw [Nat.cast_pow, mul_one]
          _ = ((p ^ (k - 1) : ℕ) : S) * (r * (p : S)) := by rw [← hr]
          _ = r * (((p ^ (k - 1) : ℕ) : S) * (p : S)) := by
            rw [← mul_assoc, Nat.cast_comm (p ^ (k - 1)) r, mul_assoc]
          _ = r * ((p ^ k : ℕ) : S) := by
            rw [← Nat.cast_mul, ← pow_succ, show k - 1 + 1 = k by omega]
          _ = r * ((p : S) ^ k) := by rw [Nat.cast_pow]
          _ = 0 := by rw [hk_spec.2, mul_zero]
      have hdense_top : ∀ J : TwoSidedIdeal S,
          J ∈ PseudoBLAlgebra.denseSetL (TwoSidedIdeal S) → J = ⊤ := by
        intro J hJD
        have hPJ : P₁ * J = P₁ :=
          (hmon.annihilator_dense_absorption hfin ⟨N, hN⟩ hP₁_ann hP₁_ne_top hJD).2.2.1
        have hp_mul : (p : S) ∈ P₁ * J := hPJ.symm ▸ TwoSidedIdeal.subset_span (Set.mem_singleton _)
        let TJ : TwoSidedIdeal S := TwoSidedIdeal.mk' {z : S | ∃ j ∈ J, z = (p : S) * j}
          ⟨0, J.zero_mem, (mul_zero _).symm⟩
          (fun ⟨j₁, hj₁, h₁⟩ ⟨j₂, hj₂, h₂⟩ ↦ ⟨j₁ + j₂, J.add_mem hj₁ hj₂, by rw [h₁, h₂, mul_add]⟩)
          (fun ⟨j, hj, h⟩ ↦ ⟨-j, J.neg_mem hj, by rw [h, mul_neg]⟩)
          (fun {u _} ⟨j, hj, h⟩ ↦ ⟨u * j, J.mul_mem_left u j hj, by
            rw [h, ← mul_assoc, ← Nat.cast_comm p u, mul_assoc]⟩)
          (fun {_ u} ⟨j, hj, h⟩ ↦ ⟨j * u, J.mul_mem_right j u hj, by rw [h, mul_assoc]⟩)
        have hPJ_le : P₁ * J ≤ TJ := by
          rw [TwoSidedIdeal.mul_le]
          intro a ha b hb
          obtain ⟨r, rfl⟩ := hP₁_mem a ha
          refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨r * b, J.mul_mem_left r b hb, ?_⟩
          rw [← mul_assoc, ← Nat.cast_comm p r, mul_assoc]
        obtain ⟨j, hjJ, hjp⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hPJ_le hp_mul)
        let Ak : TwoSidedIdeal S := TwoSidedIdeal.mk' {x : S | ((p ^ (k - 1) : ℕ) : S) * x = 0}
          (mul_zero _)
          (fun hx hy ↦ by change _ * (_ + _) = 0; rw [mul_add, hx, hy, add_zero])
          (fun hx ↦ by change _ * (-_) = 0; rw [mul_neg, hx, neg_zero])
          (fun {r x} hx ↦ by
            change ((p ^ (k - 1) : ℕ) : S) * (r * x) = 0
            rw [← mul_assoc, Nat.cast_comm (p ^ (k - 1)) r, mul_assoc, hx, mul_zero])
          (fun {x r} hx ↦ by
            change ((p ^ (k - 1) : ℕ) : S) * (x * r) = 0
            rw [← mul_assoc, hx, zero_mul])
        have h1j_Ak : 1 - j ∈ Ak := by
          rw [TwoSidedIdeal.mem_mk']
          change ((p ^ (k - 1) : ℕ) : S) * (1 - j) = 0
          have hmul_j : ((p ^ (k - 1) : ℕ) : S) * j = ((p ^ (k - 1) : ℕ) : S) := by
            calc
              ((p ^ (k - 1) : ℕ) : S) * j = (((p ^ (k - 2) * p : ℕ) : S)) * j := by
                rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
              _ = ((p ^ (k - 2) : ℕ) : S) * ((p : S) * j) := by
                push_cast; rw [mul_assoc]
              _ = ((p ^ (k - 2) : ℕ) : S) * (p : S) := by rw [← hjp]
              _ = ((p ^ (k - 1) : ℕ) : S) := by
                rw [← Nat.cast_mul, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
          rw [mul_sub, mul_one, hmul_j, sub_self]
        have hAk_ann : Ak ∈ PseudoBLAlgebra.annihilatorSetL (TwoSidedIdeal S) := by
          rcases hmon.mem_annihilatorSetL_or_mem_denseSetL hsup Ak with hA | hD
          · exact hA
          · exfalso
            have hann0 : annihilatorL Ak = ⊥ := hD
            have hpk1_ann : ((p ^ (k - 1) : ℕ) : S) ∈ annihilatorL Ak :=
              mem_annihilatorL_iff.mpr fun x hx ↦ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp hx
            rw [hann0, TwoSidedIdeal.mem_bot, Nat.cast_pow] at hpk1_ann
            exact hpk1_ne hpk1_ann
        have hAk_ne_top : Ak ≠ ⊤ := fun htop ↦ hpk1_ne <| by
          have h1Ak : (1 : S) ∈ Ak := htop ▸ TwoSidedIdeal.mem_top _
          have h1Ak' := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (1 : S)).mp h1Ak
          change ((p ^ (k - 1) : ℕ) : S) * 1 = 0 at h1Ak'
          rw [mul_one, Nat.cast_pow] at h1Ak'
          exact h1Ak'
        have hAkJ : Ak ≤ J :=
          (hmon.annihilator_dense_absorption hfin ⟨N, hN⟩ hAk_ann hAk_ne_top hJD).1
        have h1J : (1 : S) ∈ J := by
          have hadd := J.add_mem hjJ (hAkJ h1j_Ak)
          simpa only [add_sub_cancel] using hadd
        exact (TwoSidedIdeal.one_mem_iff J).mp h1J
      let Mmax : TwoSidedIdeal S := annihilatorL M
      have hle_Mmax : ∀ I : TwoSidedIdeal S, I ≠ ⊤ → I ≤ Mmax := by
        intro I hI1
        rcases hmon.mem_annihilatorSetL_or_mem_denseSetL hsup I with hA | hD
        · exact hmon.le_negL_monolith hA hI1
        · exact False.elim (hI1 (hdense_top I hD))
      have hMmax_ne_top : Mmax ≠ ⊤ := hpbl.isGeneratedByIdempotents.annihilatorL_ne_top hM0
      have hMmax_max : Mmax.IsMaximal :=
        (TwoSidedIdeal.isMaximal_iff).mpr ⟨hMmax_ne_top, fun I hI ↦ by
          by_contra hI1
          exact hI.not_ge (hle_Mmax I hI1)⟩
      have hspS : IsSpecialPrimaryRing S :=
        isSpecialPrimaryRing_of_unique_max_pow_bot
          (satisfiesPBLR1_iff_isMultiplicationRing.mp hpbl.satisfiesPBLR1)
          hMmax_max hle_Mmax hN
      exact ⟨S, inferInstance, hspS, RingHom.id S, Function.injective_id⟩

end SubdirectlyIrreducibleEmbedding

section Proposition44Main

/-- Proposition 4.4 (`\label{prop7}`): every unital pseudo BL-ring `(R : Type u) [Ring R]`
embeds injectively into a direct product `∀ i : ι, P i` of special primary rings
(`IsSpecialPrimaryRing (P i)`). -/
theorem exists_injective_pi_specialPrimary.{u} {R : Type u} [Ring R] (hpbl : IsPseudoBLRing R) :
    ∃ (ι : Type u) (P : ι → Type u) (_ : ∀ i, Ring (P i)),
      (∀ i, IsSpecialPrimaryRing (P i)) ∧
        ∃ f : R →+* ∀ i, P i, Function.Injective f := by
  classical
  let ι : Type u := {x : R // x ≠ 0}
  let K : ι → TwoSidedIdeal R :=
    fun x ↦ (exists_maximal_not_mem_twoSidedIdeal x.2).choose
  have hKspec (x : ι) := (exists_maximal_not_mem_twoSidedIdeal x.2).choose_spec
  have hex_x (x : ι) : ∃ (Q : Type u) (_ : Ring Q),
      IsSpecialPrimaryRing Q ∧ ∃ g : (R ⧸ K x) →+* Q, Function.Injective g :=
    exists_injective_specialPrimary_of_subdirectlyIrreducible.{u}
      (hpbl.quotient (K x)) (hKspec x).2.2.1
  let P : ι → Type u := fun x ↦ (hex_x x).choose
  let instP : ∀ x : ι, Ring (P x) := fun x ↦ (hex_x x).choose_spec.choose
  have hsp : ∀ x : ι, IsSpecialPrimaryRing (P x) := fun x ↦ (hex_x x).choose_spec.choose_spec.1
  let g : ∀ x : ι, (R ⧸ K x) →+* P x :=
    fun x ↦ (hex_x x).choose_spec.choose_spec.2.choose
  have hg_inj : ∀ x : ι, Function.Injective (g x) :=
    fun x ↦ (hex_x x).choose_spec.choose_spec.2.choose_spec
  let f : R →+* ∀ x : ι, P x :=
    RingHom.pi fun x ↦ (g x).comp (TwoSidedIdeal.Quotient.mkRingHom (K x))
  refine ⟨ι, P, instP, hsp, f, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hcomp : g ⟨a, ha0⟩ (TwoSidedIdeal.Quotient.mkRingHom (K ⟨a, ha0⟩) a) = 0 :=
    congrFun ha ⟨a, ha0⟩
  have hmk0 : TwoSidedIdeal.Quotient.mkRingHom (K ⟨a, ha0⟩) a = 0 :=
    (injective_iff_map_eq_zero _).mp (hg_inj ⟨a, ha0⟩) _ hcomp
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom] at hmk0
  exact (hKspec ⟨a, ha0⟩).1 (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hmk0)

end Proposition44Main

end Papers.arxiv_2104_08907
