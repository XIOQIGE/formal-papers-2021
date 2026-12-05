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
public import Papers.lipics_icalp_2021_33.BooleanChannels
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Sum Testing on the Boolean Hypercube

This module formalizes Section 2 of Bogdanov–Prakriya (ICALP 2021), establishing optimal soundness
of the four-query direct sum test (`Algorithm 1`) for functions `f : (ι → Bool) → G` valued in an
arbitrary abelian group `G`:

- **Claim 8**: algebraic difference identity expressing `D_f(π; x, y) - D_f(σ; x, z)`.
- **Claim 9**: 16-point identity relating `D_{φ, f}` (with corrected `+ f y` term) to `D_φ` and
  three `D_f` evaluations.
- **Claim 10** (Strong Majority): the plurality decoder `pluralityDecoder f` attains a `6/7`-strong
  majority on all but a `ρ(f)/12` fraction of inputs when `ρ(f) < η`.
- **Lemma 6** (Iterative Decoding): for explicit universal constant `η = 1 / 10^30 > 0`, if
  `boolRejectProb f < η`, then `φ = pluralityDecoder f` satisfies `boolDist f φ ≤ 2 * ρ(f)` and
  `boolRejectProb φ ≤ ρ(f) / 2`.
- **Proposition 5** (Soundness on `{0, 1}^n`): `boolRejectProb f ≥ min (boolDirectSumDist f / 4) η`.
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

private theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred (fun a ↦ P (e a))] :
    (univ.filter fun a ↦ P (e a)).card = (univ.filter P).card := by
  refine Finset.card_bij (fun a _ ↦ e a) ?_ ?_ ?_
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ha
  · intro a₁ _ a₂ _ h; exact e.injective h
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    simpa using hb

private theorem card_filter_equiv_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (P : γ → Prop) [DecidablePred P] [DecidablePred (fun a ↦ P (e a).2)] :
    (univ.filter fun a ↦ P (e a).2).card = Fintype.card β * (univ.filter P).card := by
  classical
  have h := card_filter_equiv e (fun bc : β × γ ↦ P bc.2)
  rw [h, ← Finset.univ_product_univ, Finset.filter_product_right, Finset.card_product,
    Finset.card_univ]

section AlgebraicIdentities

variable {ι : Type*} {D : ι → Type*} {G : Type*} [AddCommGroup G]

/-- **Claim 8**: algebraic identity expressing `D_f(π; x, y) - D_f(σ; x, z)` as a linear
combination of three `D_f` evaluations. -/
theorem claim8_identity (f : (∀ i, D i) → G) (π σ : ι → Bool) (x y z : ∀ i, D i) :
    diffOpBool f π x y - diffOpBool f σ x z =
      diffOpBool f π (mixBool π x z) y -
      diffOpBool f π (mixBool π y x) z +
      diffOpBool f (fun i ↦ xor (π i) (σ i)) (mixBool σ x z) (mixBool σ z x) := by
  have hm1 : mixBool π (mixBool π x z) y = mixBool π x y := by
    ext i; cases h : π i <;> simp [h]
  have hm2 : mixBool π y (mixBool π x z) = mixBool π y z := by
    ext i; cases h : π i <;> simp [h]
  have hm3 : mixBool π (mixBool π y x) z = mixBool π y z := by
    ext i; cases h : π i <;> simp [h]
  have hm4 : mixBool π z (mixBool π y x) = mixBool π z x := by
    ext i; cases h : π i <;> simp [h]
  have hm5 : mixBool (fun i ↦ xor (π i) (σ i)) (mixBool σ x z) (mixBool σ z x) =
      mixBool π z x := by
    ext i; cases h1 : π i <;> cases h2 : σ i <;> simp [h1, h2]
  have hm6 : mixBool (fun i ↦ xor (π i) (σ i)) (mixBool σ z x) (mixBool σ x z) =
      mixBool π x z := by
    ext i; cases h1 : π i <;> cases h2 : σ i <;> simp [h1, h2]
  simp only [diffOpBool_eq, hm1, hm2, hm3, hm4, hm5, hm6]
  abel

/-- Mixed difference operator `D_{φ, f}(σ; x, y) = φ(x) - f(x_σ y) - f(y_σ x) + f(y)`.
Note: this fixes the printed `+ f(x)` typo in `paper.md` line 273 so that `D_{f, f} = D_f`
and Claim 9 holds identically (see `README.md`, `## Formalization Notes`). -/
def diffOpMixed (φ f : (∀ i, D i) → G) (σ : ι → Bool) (x y : ∀ i, D i) : G :=
  φ x - f (mixBool σ x y) - f (mixBool σ y x) + f y

theorem diffOpMixed_self (f : (∀ i, D i) → G) (σ : ι → Bool) (x y : ∀ i, D i) :
    diffOpMixed f f σ x y = diffOpBool f σ x y := by
  simp only [diffOpMixed, diffOpBool_eq]
  abel

theorem diffOpMixed_sub_eq_diffOpBool_sub (φ f : (∀ i, D i) → G) (π σ : ι → Bool)
    (x y z : ∀ i, D i) :
    diffOpMixed φ f π x y - diffOpMixed φ f σ x z = diffOpBool f π x y - diffOpBool f σ x z := by
  simp only [diffOpMixed, diffOpBool_eq]
  abel

/-- **Claim 9 (16-point identity)**: exact algebraic identity relating four mixed differences
`D_{φ, f}` to `D_φ(π; x, y)` and three `D_f` evaluations. -/
theorem claim9_identity (φ f : (∀ i, D i) → G) (π σ : ι → Bool) (x y z w : ∀ i, D i) :
    diffOpMixed φ f σ x z -
      diffOpMixed φ f σ (mixBool π x y) (mixBool π w z) -
      diffOpMixed φ f σ (mixBool π y x) (mixBool π z w) +
      diffOpMixed φ f σ y w =
    diffOpBool φ π x y -
      diffOpBool f (fun i ↦ xor (π i) (σ i)) (mixBool σ x z) (mixBool σ y w) -
      diffOpBool f (fun i ↦ xor (π i) !(σ i)) (mixBool (fun i ↦ !(σ i)) x z)
        (mixBool (fun i ↦ !(σ i)) y w) +
      diffOpBool f π z w := by
  have h1 : mixBool (fun i ↦ xor (π i) (σ i)) (mixBool σ x z) (mixBool σ y w) =
      mixBool σ (mixBool π y x) (mixBool π z w) := by
    ext i; cases hπ : π i <;> cases hσ : σ i <;> simp [hπ, hσ]
  have h2 : mixBool (fun i ↦ xor (π i) (σ i)) (mixBool σ y w) (mixBool σ x z) =
      mixBool σ (mixBool π x y) (mixBool π w z) := by
    ext i; cases hπ : π i <;> cases hσ : σ i <;> simp [hπ, hσ]
  have h3 : mixBool (fun i ↦ !(σ i)) x z = mixBool σ z x := mixBool_not σ x z
  have h4 : mixBool (fun i ↦ !(σ i)) y w = mixBool σ w y := mixBool_not σ y w
  have h5 : mixBool (fun i ↦ xor (π i) !(σ i)) (mixBool σ z x) (mixBool σ w y) =
      mixBool σ (mixBool π z w) (mixBool π y x) := by
    ext i; cases hπ : π i <;> cases hσ : σ i <;> simp [hπ, hσ]
  have h6 : mixBool (fun i ↦ xor (π i) !(σ i)) (mixBool σ w y) (mixBool σ z x) =
      mixBool σ (mixBool π w z) (mixBool π x y) := by
    ext i; cases hπ : π i <;> cases hσ : σ i <;> simp [hπ, hσ]
  simp only [diffOpMixed, diffOpBool_eq, h1, h2, h3, h4, h5, h6]
  abel

end AlgebraicIdentities

section IterativeDecoding

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [AddCommGroup G]

/-- Explicit universal soundness threshold `η = 1 / 10^30 > 0` for Lemma 6 and Proposition 5. -/
noncomputable def boolSoundnessEta : ℝ := 1 / (10 : ℝ) ^ 30

theorem boolSoundnessEta_pos : 0 < boolSoundnessEta := by
  unfold boolSoundnessEta; positivity

theorem boolSoundnessEta_le_one : boolSoundnessEta ≤ 1 := by
  unfold boolSoundnessEta; norm_num

/-- Vote expression `f(x_π y) + f(y_π x) - f(y)` used by the iterative plurality decoder. -/
def voteVal (f : (ι → Bool) → G) (x y π : ι → Bool) : G :=
  f (mixBool π x y) + f (mixBool π y x) - f y

omit [Fintype ι] [DecidableEq ι] in
theorem diffOpMixed_eq_sub_voteVal (φ f : (ι → Bool) → G) (π x y : ι → Bool) :
    diffOpMixed φ f π x y = φ x - voteVal f x y π := by
  simp only [diffOpMixed, voteVal]
  abel

/-- Number of pairs `(π, y)` voting for group element `g` at input `x`. -/
noncomputable def voteCount (f : (ι → Bool) → G) (x : ι → Bool) (g : G) : ℕ := by
  classical
  exact (univ.filter fun py : (ι → Bool) × (ι → Bool) ↦ voteVal f x py.2 py.1 = g).card

/-- Plurality decoder `φ(x) = plurality_{π, y} (f(x_π y) + f(y_π x) - f(y))`, maximizing
`voteCount f x g` over all group values `g` achieved by `voteVal f x`. -/
noncomputable def pluralityDecoder (f : (ι → Bool) → G) (x : ι → Bool) : G := by
  classical
  let vals : Finset G := (Finset.univ : Finset ((ι → Bool) × (ι → Bool))).image
    fun py ↦ voteVal f x py.2 py.1
  have hne : vals.Nonempty :=
    ⟨voteVal f x x x, Finset.mem_image.mpr ⟨(x, x), Finset.mem_univ _, rfl⟩⟩
  exact (Finset.exists_max_image vals (voteCount f x) hne).choose

theorem voteCount_le_pluralityDecoder (f : (ι → Bool) → G) (x : ι → Bool) (g : G) :
    voteCount f x g ≤ voteCount f x (pluralityDecoder f x) := by
  classical
  unfold pluralityDecoder
  let vals : Finset G := (Finset.univ : Finset ((ι → Bool) × (ι → Bool))).image
    fun py ↦ voteVal f x py.2 py.1
  have hne : vals.Nonempty :=
    ⟨voteVal f x x x, Finset.mem_image.mpr ⟨(x, x), Finset.mem_univ _, rfl⟩⟩
  have hspec := (Finset.exists_max_image vals (voteCount f x) hne).choose_spec
  by_cases hg : g ∈ vals
  · exact hspec.2 g hg
  · have hzero : voteCount f x g = 0 := by
      unfold voteCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro py _ hEq
      exact hg (Finset.mem_image.mpr ⟨py, Finset.mem_univ _, hEq⟩)
    omega

/-- Collision probability upper-bounded by the plurality fraction:
`Pr_{π, y, σ, z}[vote(x, y, π) = vote(x, z, σ)] ≤ Pr_{π, y}[vote(x, y, π) = φ(x)]`. -/
private theorem collision_le_plurality (f : (ι → Bool) → G) (x : ι → Bool)
    [DecidableEq G] :
    (univ.filter fun t : ((ι → Bool) × (ι → Bool)) × ((ι → Bool) × (ι → Bool)) ↦
        voteVal f x t.1.2 t.1.1 = voteVal f x t.2.2 t.2.1).card ≤
      voteCount f x (pluralityDecoder f x) * Fintype.card ((ι → Bool) × (ι → Bool)) := by
  let P := (ι → Bool) × (ι → Bool)
  let h : P → G := fun py ↦ voteVal f x py.2 py.1
  let m : ℕ := voteCount f x (pluralityDecoder f x)
  have hsum :
      (univ.filter fun t : P × P ↦ h t.1 = h t.2).card =
        ∑ p : P, (univ.filter fun q : P ↦ h q = h p).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ ↦ by
      by_cases hEq : h p = h q <;> simp [hEq, eq_comm]
  rw [hsum]
  calc ∑ p : P, (univ.filter fun q : P ↦ h q = h p).card
      ≤ ∑ _p : P, m := Finset.sum_le_sum fun p _ ↦ by
        have hvc : (univ.filter fun q : P ↦ h q = h p).card = voteCount f x (h p) := by
          unfold voteCount
          congr 1
          ext q
          simp [h]
        rw [hvc]
        exact voteCount_le_pluralityDecoder f x (h p)
    _ = Fintype.card P * m := by simp
    _ = m * Fintype.card P := Nat.mul_comm _ _

/-- Measure of the weak-majority set
`WEAK-MAJ = {x | Pr_{π, y}[D_{φ, f}(π; x, y) ≠ 0] ≥ 1/7}` for `φ = pluralityDecoder f`. -/
noncomputable def weakMajMeasure (f : (ι → Bool) → G) : ℝ := by
  classical
  let φ := pluralityDecoder f
  let weakMaj : (ι → Bool) → Prop := fun x ↦
    (1 / 7 : ℝ) ≤ ((univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
      diffOpMixed φ f py.1 x py.2 ≠ 0).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 2)
  exact ((univ.filter weakMaj).card : ℝ) / (Fintype.card (ι → Bool) : ℝ)

/-- **Claim 10 (Strong Majority)**: when `boolRejectProb f < boolSoundnessEta`, the set
`WEAK-MAJ = {x | Pr_{π, y}[D_{φ, f}(π; x, y) ≠ 0] ≥ 1/7}` has measure at most
`boolRejectProb f / 12`. -/
theorem claim10_strong_majority (f : (ι → Bool) → G)
    (hρ : boolRejectProb f < boolSoundnessEta) :
    weakMajMeasure f ≤ boolRejectProb f / 12 := by
  classical
  unfold weakMajMeasure
  dsimp only
  let φ := pluralityDecoder f
  let weakMaj : (ι → Bool) → Prop := fun x ↦
    (1 / 7 : ℝ) ≤ ((univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
      diffOpMixed φ f py.1 x py.2 ≠ 0).card : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 2)
  let N : ℝ := (Fintype.card (ι → Bool) : ℝ)
  have hNpos : 0 < N := by dsimp only [N]; positivity
  -- Define `BAD_f` as the set of query vectors whose `diffOpBool` is nonzero.
  let BAD : (ι → Q4) → Prop := fun v ↦
    let t := q4PiEquiv ι v
    f t.1 + f t.2.2.2 - f t.2.1 - f t.2.2.1 ≠ 0
  have hBAD_iff : ∀ π x y : ι → Bool, BAD (testQueries π x y) ↔ diffOpBool f π x y ≠ 0 := by
    intro π x y
    simp only [BAD, q4PiEquiv_testQueries_eq, diffOpBool_eq]
  have hρ_eq :
      ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries t.1 t.2.1 t.2.2)).card : ℝ) / (N ^ 3) = boolRejectProb f := by
    rw [boolRejectProb_eq]
    congr 1
    congr 1
    congr 1
    ext t
    simp [hBAD_iff]
  let A₁ : (ι → Bool) → Prop := fun x ↦
    (1 / 21 : ℝ) ≤ ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
      BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1)).card : ℝ) / (N ^ 3)
  let A₁' : (ι → Bool) → Prop := fun x ↦
    (1 / 21 : ℝ) ≤ ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
      BAD (testQueries t.1 (mixBool t.1 t.2.1 x) t.2.2)).card : ℝ) / (N ^ 3)
  let A₂ : (ι → Bool) → Prop := fun x ↦
    (1 / 21 : ℝ) ≤ ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
      BAD (testQueries (fun i ↦ xor (t.1 i) (t.2.1 i)) (mixBool t.2.1 x t.2.2)
        (mixBool t.2.1 t.2.2 x))).card : ℝ) / (N ^ 3)
  -- `A₁'` equals `A₁` via swapping `y` and `z` and complementing `π`.
  have hA₁'_eq : ∀ x, A₁' x ↔ A₁ x := by
    intro x
    have hcard :
        (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries t.1 (mixBool t.1 t.2.1 x) t.2.2)).card =
        (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1)).card := by
      let swap : ((ι → Bool) × (ι → Bool) × (ι → Bool)) ≃
          ((ι → Bool) × (ι → Bool) × (ι → Bool)) :=
        { toFun := fun t ↦ (fun i ↦ !(t.1 i), t.2.2, t.2.1)
          invFun := fun t ↦ (fun i ↦ !(t.1 i), t.2.2, t.2.1)
          left_inv := fun ⟨π, y, z⟩ ↦ by ext i <;> simp
          right_inv := fun ⟨π, y, z⟩ ↦ by ext i <;> simp }
      have h := card_filter_equiv swap
        (fun t ↦ BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1))
      refine Eq.trans ?_ h
      congr 1
      ext ⟨π, y, z⟩
      simp only [mem_filter, mem_univ, true_and, swap, Equiv.coe_fn_mk, hBAD_iff]
      rw [mixBool_not, diffOpBool_not]
    simp only [A₁', A₁, hcard]
  -- Show `weakMaj x → A₁ x ∨ A₁' x ∨ A₂ x`.
  have hsub : ∀ x, weakMaj x → A₁ x ∨ A₁' x ∨ A₂ x := by
    intro x hx
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h1, h1', h2⟩
    -- Collision non-equality probability is at least `weakMaj` fraction (`≥ 1/7`).
    have hcoll_ge :
        (1 / 7 : ℝ) ≤ ((univ.filter fun t : ((ι → Bool) × (ι → Bool)) × ((ι → Bool) × (ι → Bool)) ↦
          diffOpMixed φ f t.1.1 x t.1.2 ≠ diffOpMixed φ f t.2.1 x t.2.2).card : ℝ) / (N ^ 4) := by
      let P := (ι → Bool) × (ι → Bool)
      have hcardP : (Fintype.card P : ℝ) = N ^ 2 := by
        simp only [P, Fintype.card_prod, N]; push_cast; ring
      have hcompl :
          (univ.filter fun t : P × P ↦
            diffOpMixed φ f t.1.1 x t.1.2 ≠ diffOpMixed φ f t.2.1 x t.2.2).card +
          (univ.filter fun t : P × P ↦
            voteVal f x t.1.2 t.1.1 = voteVal f x t.2.2 t.2.1).card =
          Fintype.card P * Fintype.card P := by
        have hEq_iff : ∀ t : P × P,
            (diffOpMixed φ f t.1.1 x t.1.2 = diffOpMixed φ f t.2.1 x t.2.2) ↔
            (voteVal f x t.1.2 t.1.1 = voteVal f x t.2.2 t.2.1) := by
          intro t
          simp only [diffOpMixed_eq_sub_voteVal]
          constructor
          · intro h; exact sub_right_inj.mp h
          · intro h; rw [h]
        have h1' := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (P × P)))
          (p := fun t : P × P ↦ diffOpMixed φ f t.1.1 x t.1.2 ≠ diffOpMixed φ f t.2.1 x t.2.2)
        rw [Finset.card_univ, Fintype.card_prod] at h1'
        convert h1' using 2
        congr 1; ext t; simp [hEq_iff t]
      have hvote_compl :
          (univ.filter fun py : P ↦ diffOpMixed φ f py.1 x py.2 ≠ 0).card +
            voteCount f x (φ x) = Fintype.card P := by
        have hEq_iff : ∀ py : P,
            (diffOpMixed φ f py.1 x py.2 = 0) ↔ (voteVal f x py.2 py.1 = φ x) := by
          intro py
          rw [diffOpMixed_eq_sub_voteVal, sub_eq_zero, eq_comm]
        have h1' := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset P))
          (p := fun py : P ↦ diffOpMixed φ f py.1 x py.2 ≠ 0)
        rw [Finset.card_univ] at h1'
        convert h1' using 2
        unfold voteCount
        congr 1; ext py; simp [hEq_iff py]
      have hcol := collision_le_plurality f x
      have hcast_col :
          ((univ.filter fun t : P × P ↦
            voteVal f x t.1.2 t.1.1 = voteVal f x t.2.2 t.2.1).card : ℝ) ≤
          (voteCount f x (φ x) : ℝ) * N ^ 2 := by
        have := Nat.cast_le (α := ℝ).mpr hcol
        rw [Nat.cast_mul] at this
        change ((univ.filter fun t : P × P ↦
          voteVal f x t.1.2 t.1.1 = voteVal f x t.2.2 t.2.1).card : ℝ) ≤
          (voteCount f x (φ x) : ℝ) * (Fintype.card P : ℝ) at this
        rwa [hcardP] at this
      have hcast_compl :
          ((univ.filter fun t : P × P ↦
            diffOpMixed φ f t.1.1 x t.1.2 ≠ diffOpMixed φ f t.2.1 x t.2.2).card : ℝ) +
          ((univ.filter fun t : P × P ↦
            voteVal f x t.1.2 t.1.1 = voteVal f x t.2.2 t.2.1).card : ℝ) = N ^ 4 := by
        have := congrArg (Nat.cast (R := ℝ)) hcompl
        simp only [Nat.cast_add, Nat.cast_mul, hcardP] at this
        linarith
      have hcast_v :
          ((univ.filter fun py : P ↦ diffOpMixed φ f py.1 x py.2 ≠ 0).card : ℝ) +
            (voteCount f x (φ x) : ℝ) = N ^ 2 := by
        have := congrArg (Nat.cast (R := ℝ)) hvote_compl
        simpa only [Nat.cast_add, hcardP] using this
      have hx' : (1 / 7 : ℝ) * N ^ 2 ≤
          ((univ.filter fun py : P ↦ diffOpMixed φ f py.1 x py.2 ≠ 0).card : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < N ^ 2)).mp hx
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < N ^ 4)]
      nlinarith
    -- Upper bound the same probability using Claim 8 and union bound (`< 3 / 21 = 1 / 7`).
    let S4 := ((ι → Bool) × (ι → Bool)) × ((ι → Bool) × (ι → Bool))
    have hcard_ub :
        (univ.filter fun t : S4 ↦
          diffOpMixed φ f t.1.1 x t.1.2 ≠ diffOpMixed φ f t.2.1 x t.2.2).card ≤
        (univ.filter fun t : S4 ↦ BAD (testQueries t.1.1 (mixBool t.1.1 x t.2.2) t.1.2)).card +
        (univ.filter fun t : S4 ↦ BAD (testQueries t.1.1 (mixBool t.1.1 t.1.2 x) t.2.2)).card +
        (univ.filter fun t : S4 ↦ BAD (testQueries (fun i ↦ xor (t.1.1 i) (t.2.1 i))
          (mixBool t.2.1 x t.2.2) (mixBool t.2.1 t.2.2 x))).card := by
      let E0 := univ.filter fun t : S4 ↦
        diffOpMixed φ f t.1.1 x t.1.2 ≠ diffOpMixed φ f t.2.1 x t.2.2
      let E1 := univ.filter fun t : S4 ↦ BAD (testQueries t.1.1 (mixBool t.1.1 x t.2.2) t.1.2)
      let E2 := univ.filter fun t : S4 ↦ BAD (testQueries t.1.1 (mixBool t.1.1 t.1.2 x) t.2.2)
      let E3 := univ.filter fun t : S4 ↦ BAD (testQueries (fun i ↦ xor (t.1.1 i) (t.2.1 i))
        (mixBool t.2.1 x t.2.2) (mixBool t.2.1 t.2.2 x))
      have hcov : E0 ⊆ (E1 ∪ E2) ∪ E3 := by
        intro t ht
        simp only [E0, mem_filter, mem_univ, true_and] at ht
        simp only [E1, E2, E3, mem_union, mem_filter, mem_univ, true_and, hBAD_iff]
        by_contra h0
        push Not at h0
        rcases h0 with ⟨⟨ha, hb⟩, hc⟩
        apply ht
        apply sub_eq_zero.mp
        rw [diffOpMixed_sub_eq_diffOpBool_sub, claim8_identity, ha, hb, hc]
        simp
      exact (Finset.card_le_card hcov).trans
        ((Finset.card_union_le (E1 ∪ E2) E3).trans
          (Nat.add_le_add_right (Finset.card_union_le E1 E2) _))
    -- Drop the unused dummy variable in each of the 3 counts (factor `Fintype.card (ι → Bool)`).
    have hdrop1 :
        (univ.filter fun t : S4 ↦ BAD (testQueries t.1.1 (mixBool t.1.1 x t.2.2) t.1.2)).card =
        Fintype.card (ι → Bool) *
          (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1)).card := by
      let e : S4 ≃ (ι → Bool) × ((ι → Bool) × (ι → Bool) × (ι → Bool)) :=
        { toFun := fun t ↦ (t.2.1, (t.1.1, t.1.2, t.2.2))
          invFun := fun s ↦ ((s.2.1, s.2.2.1), (s.1, s.2.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
      exact card_filter_equiv_snd e
        (fun s ↦ BAD (testQueries s.1 (mixBool s.1 x s.2.2) s.2.1))
    have hdrop2 :
        (univ.filter fun t : S4 ↦ BAD (testQueries t.1.1 (mixBool t.1.1 t.1.2 x) t.2.2)).card =
        Fintype.card (ι → Bool) *
          (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            BAD (testQueries t.1 (mixBool t.1 t.2.1 x) t.2.2)).card := by
      let e : S4 ≃ (ι → Bool) × ((ι → Bool) × (ι → Bool) × (ι → Bool)) :=
        { toFun := fun t ↦ (t.2.1, (t.1.1, t.1.2, t.2.2))
          invFun := fun s ↦ ((s.2.1, s.2.2.1), (s.1, s.2.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
      exact card_filter_equiv_snd e
        (fun s ↦ BAD (testQueries s.1 (mixBool s.1 s.2.1 x) s.2.2))
    have hdrop3 :
        (univ.filter fun t : S4 ↦ BAD (testQueries (fun i ↦ xor (t.1.1 i) (t.2.1 i))
          (mixBool t.2.1 x t.2.2) (mixBool t.2.1 t.2.2 x))).card =
        Fintype.card (ι → Bool) *
          (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            BAD (testQueries (fun i ↦ xor (t.1 i) (t.2.1 i)) (mixBool t.2.1 x t.2.2)
              (mixBool t.2.1 t.2.2 x))).card := by
      let e : S4 ≃ (ι → Bool) × ((ι → Bool) × (ι → Bool) × (ι → Bool)) :=
        { toFun := fun t ↦ (t.1.2, (t.1.1, t.2.1, t.2.2))
          invFun := fun s ↦ ((s.2.1, s.1), (s.2.2.1, s.2.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
      exact card_filter_equiv_snd e (fun s ↦ BAD (testQueries (fun i ↦ xor (s.1 i) (s.2.1 i))
        (mixBool s.2.1 x s.2.2) (mixBool s.2.1 s.2.2 x)))
    rw [hdrop1, hdrop2, hdrop3] at hcard_ub
    have hcast_ub :
        ((univ.filter fun t : S4 ↦
          diffOpMixed φ f t.1.1 x t.1.2 ≠ diffOpMixed φ f t.2.1 x t.2.2).card : ℝ) / (N ^ 4) ≤
        ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1)).card : ℝ) / (N ^ 3) +
        ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries t.1 (mixBool t.1 t.2.1 x) t.2.2)).card : ℝ) / (N ^ 3) +
        ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries (fun i ↦ xor (t.1 i) (t.2.1 i)) (mixBool t.2.1 x t.2.2)
            (mixBool t.2.1 t.2.2 x))).card : ℝ) / (N ^ 3) := by
      have hnat := Nat.cast_le (α := ℝ).mpr hcard_ub
      simp only [Nat.cast_add, Nat.cast_mul] at hnat
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < N ^ 4)]
      have hNne : N ≠ 0 := hNpos.ne'
      have hrhs :
          (((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1)).card : ℝ) / N ^ 3 +
          ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            BAD (testQueries t.1 (mixBool t.1 t.2.1 x) t.2.2)).card : ℝ) / N ^ 3 +
          ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            BAD (testQueries (fun i ↦ xor (t.1 i) (t.2.1 i)) (mixBool t.2.1 x t.2.2)
              (mixBool t.2.1 t.2.2 x))).card : ℝ) / N ^ 3) * N ^ 4 =
          N * ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            BAD (testQueries t.1 (mixBool t.1 x t.2.2) t.2.1)).card : ℝ) +
          N * ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            BAD (testQueries t.1 (mixBool t.1 t.2.1 x) t.2.2)).card : ℝ) +
          N * ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            BAD (testQueries (fun i ↦ xor (t.1 i) (t.2.1 i)) (mixBool t.2.1 x t.2.2)
              (mixBool t.2.1 t.2.2 x))).card : ℝ) := by
        field_simp
      rw [hrhs]
      exact hnat
    linarith [hcoll_ge, hcast_ub, h1, h1', h2]
  -- Apply union bound + Lemma 7(i) and 7(ii).
  have hcard_wm : (univ.filter weakMaj).card ≤
      (univ.filter A₁).card + (univ.filter A₁).card + (univ.filter A₂).card := by
    have hcov : univ.filter weakMaj ⊆ (univ.filter A₁ ∪ univ.filter A₁') ∪ univ.filter A₂ := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
      rcases hsub x hx with h | h | h
      · left; left; exact h
      · left; right; exact h
      · right; exact h
    have hcard_eq : (univ.filter A₁').card = (univ.filter A₁).card := by
      congr 1; ext x; simp [hA₁'_eq]
    have hc1 := Finset.card_le_card hcov
    have hc2 := Finset.card_union_le (univ.filter A₁ ∪ univ.filter A₁') (univ.filter A₂)
    have hc3 := Finset.card_union_le (univ.filter A₁) (univ.filter A₁')
    omega
  have hl7i := lemma7_i BAD
  have hl7ii := lemma7_ii BAD
  rw [hρ_eq] at hl7i hl7ii
  have hcast_wm : ((univ.filter weakMaj).card : ℝ) / N ≤
      3 * (21 : ℝ) ^ 2 * boolRejectProb f ^ ((4 : ℝ) / 3) := by
    have hnat := Nat.cast_le (α := ℝ).mpr hcard_wm
    simp only [Nat.cast_add] at hnat
    have hdiv := div_le_div_of_nonneg_right hnat hNpos.le
    rw [add_div, add_div] at hdiv
    linarith [hdiv, hl7i, hl7ii]
  -- Show `3 * 21^2 * ρ^(4/3) ≤ ρ / 12` when `0 ≤ ρ < 1 / 10^30`.
  have hρ0 : 0 ≤ boolRejectProb f := boolRejectProb_nonneg f
  have hsplit : boolRejectProb f ^ ((4 : ℝ) / 3) =
      boolRejectProb f * boolRejectProb f ^ ((1 : ℝ) / 3) := by
    by_cases hz : boolRejectProb f = 0
    · rw [hz, Real.zero_rpow (by norm_num), zero_mul]
    · rw [← Real.rpow_one_add' hρ0 (by norm_num)]
      norm_num
  have hcube : boolRejectProb f ^ ((1 : ℝ) / 3) ≤ 1 / (10 : ℝ) ^ 10 := by
    have h1 := Real.rpow_le_rpow hρ0 hρ.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    refine h1.trans_eq ?_
    unfold boolSoundnessEta
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (10 : ℝ) 30,
      ← Real.rpow_mul (by norm_num), one_div]
    norm_num
  rw [hsplit] at hcast_wm
  calc ((univ.filter weakMaj).card : ℝ) / N
      ≤ 3 * (21 : ℝ) ^ 2 * (boolRejectProb f * boolRejectProb f ^ ((1 : ℝ) / 3)) := hcast_wm
    _ ≤ 3 * (21 : ℝ) ^ 2 * (boolRejectProb f * (1 / (10 : ℝ) ^ 10)) := by
        nlinarith [hcube, hρ0]
    _ ≤ boolRejectProb f / 12 := by nlinarith [hρ0]

/-- **Lemma 6 (Iterative decoding)**: for `boolRejectProb f < boolSoundnessEta`, the plurality
decoded function `φ = pluralityDecoder f` satisfies `boolDist f φ ≤ 2 * boolRejectProb f` and
`boolRejectProb φ ≤ boolRejectProb f / 2`. -/
theorem lemma6_iterative_decoding (f : (ι → Bool) → G)
    (hρ : boolRejectProb f < boolSoundnessEta) :
    let φ := pluralityDecoder f
    boolDist f φ ≤ 2 * boolRejectProb f ∧ boolRejectProb φ ≤ boolRejectProb f / 2 := by
  classical
  intro φ
  let N : ℝ := (Fintype.card (ι → Bool) : ℝ)
  have hNpos : 0 < N := by dsimp only [N]; positivity
  -- Part (i): `boolDist f φ ≤ 2 * boolRejectProb f` by Markov's inequality.
  have hpart1 : boolDist f φ ≤ 2 * boolRejectProb f := by
    -- If `f x ≠ φ x`, then at least half of `(π, y)` have `diffOpBool f π x y ≠ 0`.
    have hhalf : ∀ x : ι → Bool, f x ≠ φ x →
        Fintype.card ((ι → Bool) × (ι → Bool)) ≤
          2 * (univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
            diffOpBool f py.1 x py.2 ≠ 0).card := by
      intro x hne
      let P := (ι → Bool) × (ι → Bool)
      have hdisj : Disjoint
          (univ.filter fun py : P ↦ voteVal f x py.2 py.1 = f x)
          (univ.filter fun py : P ↦ voteVal f x py.2 py.1 = φ x) := by
        rw [Finset.disjoint_filter]
        intro py _ h1 h2
        exact hne (h1.symm.trans h2)
      have hle_tot :
          voteCount f x (f x) + voteCount f x (φ x) ≤ Fintype.card P := by
        unfold voteCount
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hmax : voteCount f x (f x) ≤ voteCount f x (φ x) :=
        voteCount_le_pluralityDecoder f x (f x)
      have hcompl :
          (univ.filter fun py : P ↦ diffOpBool f py.1 x py.2 ≠ 0).card +
            voteCount f x (f x) = Fintype.card P := by
        have hEq_iff : ∀ py : P,
            (diffOpBool f py.1 x py.2 = 0) ↔ (voteVal f x py.2 py.1 = f x) := by
          intro py
          rw [← diffOpMixed_self, diffOpMixed_eq_sub_voteVal, sub_eq_zero, eq_comm]
        have h1' := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset P))
          (p := fun py : P ↦ diffOpBool f py.1 x py.2 ≠ 0)
        rw [Finset.card_univ] at h1'
        convert h1' using 2
        unfold voteCount
        congr 1; ext py; simp [hEq_iff py]
      change Fintype.card P ≤ 2 * (univ.filter fun py : P ↦ diffOpBool f py.1 x py.2 ≠ 0).card
      omega
    have hsum_card :
        (univ.filter fun x : ι → Bool ↦ f x ≠ φ x).card *
          Fintype.card ((ι → Bool) × (ι → Bool)) ≤
        2 * (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          diffOpBool f t.1 t.2.1 t.2.2 ≠ 0).card := by
      have htot :
          (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            diffOpBool f t.1 t.2.1 t.2.2 ≠ 0).card =
          ∑ x : ι → Bool, (univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
            diffOpBool f py.1 x py.2 ≠ 0).card := by
        let e : ((ι → Bool) × (ι → Bool) × (ι → Bool)) ≃
            ((ι → Bool) × ((ι → Bool) × (ι → Bool))) :=
          { toFun := fun t ↦ (t.2.1, (t.1, t.2.2))
            invFun := fun s ↦ (s.2.1, s.1, s.2.2)
            left_inv := fun ⟨_, _, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _⟩ ↦ rfl }
        have h := card_filter_equiv e (fun s ↦ diffOpBool f s.2.1 s.1 s.2.2 ≠ 0)
        dsimp only [e, Equiv.coe_fn_mk] at h
        rw [h, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm
      rw [htot, Finset.mul_sum]
      calc (univ.filter fun x : ι → Bool ↦ f x ≠ φ x).card *
            Fintype.card ((ι → Bool) × (ι → Bool))
          = ∑ _x ∈ univ.filter fun x : ι → Bool ↦ f x ≠ φ x,
              Fintype.card ((ι → Bool) × (ι → Bool)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ univ.filter fun x : ι → Bool ↦ f x ≠ φ x,
              2 * (univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
                diffOpBool f py.1 x py.2 ≠ 0).card :=
              Finset.sum_le_sum fun x hx ↦ hhalf x (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x : ι → Bool, 2 * (univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
              diffOpBool f py.1 x py.2 ≠ 0).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [boolDist_eq, boolRejectProb_eq]
    have hnat := Nat.cast_le (α := ℝ).mpr hsum_card
    simp only [Nat.cast_mul, Fintype.card_prod] at hnat
    change ((univ.filter fun x : ι → Bool ↦ f x ≠ φ x).card : ℝ) / N ≤
      2 * (((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        diffOpBool f t.1 t.2.1 t.2.2 ≠ 0).card : ℝ) / N ^ 3)
    rw [div_le_iff₀ hNpos]
    have hmul : 2 * (((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        diffOpBool f t.1 t.2.1 t.2.2 ≠ 0).card : ℝ) / N ^ 3) * N =
        (2 * ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          diffOpBool f t.1 t.2.1 t.2.2 ≠ 0).card : ℝ)) / N ^ 2 := by
      have hNne : N ≠ 0 := hNpos.ne'
      field_simp
    rw [hmul, le_div_iff₀ (by positivity : (0 : ℝ) < N ^ 2)]
    change ((univ.filter fun x : ι → Bool ↦ f x ≠ φ x).card : ℝ) * (N * N) ≤
      2 * ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        diffOpBool f t.1 t.2.1 t.2.2 ≠ 0).card : ℝ) at hnat
    have hsq : N * N = N ^ 2 := by ring
    nlinarith [hnat, hsq]
  -- Part (ii): `boolRejectProb φ ≤ boolRejectProb f / 2`.
  have hpart2 : boolRejectProb φ ≤ boolRejectProb f / 2 := by
    let BAD : (ι → Q4) → Prop := fun v ↦
      let t := q4PiEquiv ι v
      f t.1 + f t.2.2.2 - f t.2.1 - f t.2.2.1 ≠ 0
    have hBAD_iff : ∀ π x y : ι → Bool, BAD (testQueries π x y) ↔ diffOpBool f π x y ≠ 0 := by
      intro π x y
      simp only [BAD, q4PiEquiv_testQueries_eq, diffOpBool_eq]
    have hρ_eq :
        ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          BAD (testQueries t.1 t.2.1 t.2.2)).card : ℝ) / (N ^ 3) = boolRejectProb f := by
      rw [boolRejectProb_eq]
      congr 1
      congr 1
      congr 1
      ext t
      simp [hBAD_iff]
    let weakMaj : (ι → Bool) → Prop := fun x ↦
      (1 / 7 : ℝ) ≤ ((univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
        diffOpMixed φ f py.1 x py.2 ≠ 0).card : ℝ) / (N ^ 2)
    let A₃ : (ι → Bool) × (ι → Bool) × (ι → Bool) → Prop := fun pxy ↦
      (1 / 7 : ℝ) ≤ ((univ.filter fun szw : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries (fun i ↦ xor (pxy.1 i) (szw.1 i)) (mixBool szw.1 pxy.2.1 szw.2.1)
          (mixBool szw.1 pxy.2.2 szw.2.2))).card : ℝ) / (N ^ 3)
    let A₄ : (ι → Bool) → Prop := fun π ↦
      (1 / 7 : ℝ) ≤ ((univ.filter fun zw : (ι → Bool) × (ι → Bool) ↦
        BAD (testQueries π zw.1 zw.2)).card : ℝ) / (N ^ 2)
    -- If `(π, x, y)` avoids `weakMaj` on `x, y, x_π y, y_π x`, avoids `A₃`, and `π` avoids `A₄`,
    -- then `diffOpBool φ π x y = 0`.
    have hgood_zero : ∀ t : (ι → Bool) × (ι → Bool) × (ι → Bool),
        ¬ weakMaj t.2.1 → ¬ weakMaj t.2.2 →
        ¬ weakMaj (mixBool t.1 t.2.1 t.2.2) → ¬ weakMaj (mixBool t.1 t.2.2 t.2.1) →
        ¬ A₃ t → ¬ A₄ t.1 → diffOpBool φ t.1 t.2.1 t.2.2 = 0 := by
      rintro ⟨π, x, y⟩ hwx hwy hwxy hwyx hA3 hA4
      by_contra hne
      let S3 := (ι → Bool) × (ι → Bool) × (ι → Bool)
      -- Every `(σ, z, w) : S3` violates at least one of the 7 terms of Claim 9.
      let B1 := univ.filter fun szw : S3 ↦ diffOpMixed φ f szw.1 x szw.2.1 ≠ 0
      let B2 := univ.filter fun szw : S3 ↦
        diffOpMixed φ f szw.1 (mixBool π x y) (mixBool π szw.2.2 szw.2.1) ≠ 0
      let B3 := univ.filter fun szw : S3 ↦
        diffOpMixed φ f szw.1 (mixBool π y x) (mixBool π szw.2.1 szw.2.2) ≠ 0
      let B4 := univ.filter fun szw : S3 ↦ diffOpMixed φ f szw.1 y szw.2.2 ≠ 0
      let B5 := univ.filter fun szw : S3 ↦
        BAD (testQueries (fun i ↦ xor (π i) (szw.1 i)) (mixBool szw.1 x szw.2.1)
          (mixBool szw.1 y szw.2.2))
      let B6 := univ.filter fun szw : S3 ↦
        BAD (testQueries (fun i ↦ xor (π i) !(szw.1 i))
          (mixBool (fun i ↦ !(szw.1 i)) x szw.2.1) (mixBool (fun i ↦ !(szw.1 i)) y szw.2.2))
      let B7 := univ.filter fun szw : S3 ↦ BAD (testQueries π szw.2.1 szw.2.2)
      have hcov : (Finset.univ : Finset S3) ⊆
          (((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7 := by
        intro szw _
        simp only [B1, B2, B3, B4, B5, B6, B7, mem_union, mem_filter, mem_univ, true_and, hBAD_iff]
        by_contra h0
        push Not at h0
        rcases h0 with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
        have h9 := claim9_identity φ f π szw.1 x y szw.2.1 szw.2.2
        rw [h1, h2, h3, h4, h5, h6, h7] at h9
        simp only [sub_zero, add_zero] at h9
        exact hne h9.symm
      have hcard_tot : Fintype.card S3 ≤
          B1.card + B2.card + B3.card + B4.card + B5.card + B6.card + B7.card := by
        have h0 := Finset.card_le_card hcov
        rw [Finset.card_univ] at h0
        have u1 := Finset.card_union_le (((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) B7
        have u2 := Finset.card_union_le ((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5) B6
        have u3 := Finset.card_union_le (((B1 ∪ B2) ∪ B3) ∪ B4) B5
        have u4 := Finset.card_union_le ((B1 ∪ B2) ∪ B3) B4
        have u5 := Finset.card_union_le (B1 ∪ B2) B3
        have u6 := Finset.card_union_le B1 B2
        omega
      -- Each of `B1..B7` has size `< N^3 / 7`.
      have hB1 : (B1.card : ℝ) < N ^ 3 / 7 := by
        have hcard : B1.card = Fintype.card (ι → Bool) *
            (univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
              diffOpMixed φ f py.1 x py.2 ≠ 0).card := by
          let e : S3 ≃ (ι → Bool) × ((ι → Bool) × (ι → Bool)) :=
            { toFun := fun s ↦ (s.2.2, (s.1, s.2.1))
              invFun := fun t ↦ (t.2.1, t.2.2, t.1)
              left_inv := fun ⟨_, _, _⟩ ↦ rfl
              right_inv := fun ⟨_, _, _⟩ ↦ rfl }
          exact card_filter_equiv_snd e (fun py ↦ diffOpMixed φ f py.1 x py.2 ≠ 0)
        rw [hcard, Nat.cast_mul]
        have hlt := not_le.mp hwx
        have hlt2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < N ^ 2)).mp hlt
        nlinarith
      have hB4 : (B4.card : ℝ) < N ^ 3 / 7 := by
        have hcard : B4.card = Fintype.card (ι → Bool) *
            (univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
              diffOpMixed φ f py.1 y py.2 ≠ 0).card := by
          let e : S3 ≃ (ι → Bool) × ((ι → Bool) × (ι → Bool)) :=
            { toFun := fun s ↦ (s.2.1, (s.1, s.2.2))
              invFun := fun t ↦ (t.2.1, t.1, t.2.2)
              left_inv := fun ⟨_, _, _⟩ ↦ rfl
              right_inv := fun ⟨_, _, _⟩ ↦ rfl }
          exact card_filter_equiv_snd e (fun py ↦ diffOpMixed φ f py.1 y py.2 ≠ 0)
        rw [hcard, Nat.cast_mul]
        have hlt := not_le.mp hwy
        have hlt2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < N ^ 2)).mp hlt
        nlinarith
      let hmix_bij : ((ι → Bool) × (ι → Bool)) ≃ ((ι → Bool) × (ι → Bool)) :=
        { toFun := fun zw ↦ (mixBool π zw.2 zw.1, mixBool π zw.1 zw.2)
          invFun := fun uv ↦ (mixBool π uv.2 uv.1, mixBool π uv.1 uv.2)
          left_inv := fun ⟨z, w⟩ ↦ by
            ext i <;> cases h : π i <;> simp [h]
          right_inv := fun ⟨u, v⟩ ↦ by
            ext i <;> cases h : π i <;> simp [h] }
      have hB2 : (B2.card : ℝ) < N ^ 3 / 7 := by
        have hcard : B2.card = Fintype.card (ι → Bool) *
            (univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
              diffOpMixed φ f py.1 (mixBool π x y) py.2 ≠ 0).card := by
          let e : S3 ≃ (ι → Bool) × ((ι → Bool) × (ι → Bool)) :=
            { toFun := fun s ↦ ((hmix_bij (s.2.1, s.2.2)).2, (s.1, (hmix_bij (s.2.1, s.2.2)).1))
              invFun := fun t ↦
                let zw := hmix_bij.symm (t.2.2, t.1)
                (t.2.1, zw.1, zw.2)
              left_inv := fun ⟨σ, z, w⟩ ↦ by
                simp
              right_inv := fun ⟨v, σ, u⟩ ↦ by
                simp }
          convert card_filter_equiv_snd e (fun py ↦ diffOpMixed φ f py.1 (mixBool π x y) py.2 ≠ 0)
        rw [hcard, Nat.cast_mul]
        have hlt := not_le.mp hwxy
        have hlt2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < N ^ 2)).mp hlt
        nlinarith
      have hB3 : (B3.card : ℝ) < N ^ 3 / 7 := by
        have hcard : B3.card = Fintype.card (ι → Bool) *
            (univ.filter fun py : (ι → Bool) × (ι → Bool) ↦
              diffOpMixed φ f py.1 (mixBool π y x) py.2 ≠ 0).card := by
          let e : S3 ≃ (ι → Bool) × ((ι → Bool) × (ι → Bool)) :=
            { toFun := fun s ↦ ((hmix_bij (s.2.1, s.2.2)).1, (s.1, (hmix_bij (s.2.1, s.2.2)).2))
              invFun := fun t ↦
                let zw := hmix_bij.symm (t.1, t.2.2)
                (t.2.1, zw.1, zw.2)
              left_inv := fun ⟨σ, z, w⟩ ↦ by
                simp
              right_inv := fun ⟨u, σ, v⟩ ↦ by
                simp }
          convert card_filter_equiv_snd e (fun py ↦ diffOpMixed φ f py.1 (mixBool π y x) py.2 ≠ 0)
        rw [hcard, Nat.cast_mul]
        have hlt := not_le.mp hwyx
        have hlt2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < N ^ 2)).mp hlt
        nlinarith
      have hB5 : (B5.card : ℝ) < N ^ 3 / 7 := by
        have hlt := not_le.mp hA3
        have hlt2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < N ^ 3)).mp hlt
        linarith
      have hB6 : (B6.card : ℝ) < N ^ 3 / 7 := by
        have hcard : B6.card = B5.card := by
          let flip : S3 ≃ S3 :=
            { toFun := fun s ↦ (fun i ↦ !(s.1 i), s.2.1, s.2.2)
              invFun := fun s ↦ (fun i ↦ !(s.1 i), s.2.1, s.2.2)
              left_inv := fun ⟨σ, z, w⟩ ↦ by ext i <;> simp
              right_inv := fun ⟨σ, z, w⟩ ↦ by ext i <;> simp }
          exact card_filter_equiv flip (fun szw ↦
            BAD (testQueries (fun i ↦ xor (π i) (szw.1 i)) (mixBool szw.1 x szw.2.1)
              (mixBool szw.1 y szw.2.2)))
        rw [hcard]; exact hB5
      have hB7 : (B7.card : ℝ) < N ^ 3 / 7 := by
        have hcard : B7.card = Fintype.card (ι → Bool) *
            (univ.filter fun zw : (ι → Bool) × (ι → Bool) ↦
              BAD (testQueries π zw.1 zw.2)).card := by
          let e : S3 ≃ (ι → Bool) × ((ι → Bool) × (ι → Bool)) :=
            { toFun := fun s ↦ (s.1, (s.2.1, s.2.2))
              invFun := fun t ↦ (t.1, t.2.1, t.2.2)
              left_inv := fun ⟨_, _, _⟩ ↦ rfl
              right_inv := fun ⟨_, _, _⟩ ↦ rfl }
          exact card_filter_equiv_snd e (fun zw ↦ BAD (testQueries π zw.1 zw.2))
        rw [hcard, Nat.cast_mul]
        have hlt := not_le.mp hA4
        have hlt2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < N ^ 2)).mp hlt
        nlinarith
      have hS3 : (Fintype.card S3 : ℝ) = N ^ 3 := by
        simp only [S3, Fintype.card_prod, N]; push_cast; ring
      have hnat := Nat.cast_le (α := ℝ).mpr hcard_tot
      simp only [Nat.cast_add, hS3] at hnat
      linarith
    -- Union bound over the 6 bad events defining `BAD_φ`.
    let S3 := (ι → Bool) × (ι → Bool) × (ι → Bool)
    let E1 := univ.filter fun t : S3 ↦ weakMaj t.2.1
    let E2 := univ.filter fun t : S3 ↦ weakMaj t.2.2
    let E3 := univ.filter fun t : S3 ↦ weakMaj (mixBool t.1 t.2.1 t.2.2)
    let E4 := univ.filter fun t : S3 ↦ weakMaj (mixBool t.1 t.2.2 t.2.1)
    let E5 := univ.filter A₃
    let E6 := univ.filter fun t : S3 ↦ A₄ t.1
    have hcov : (univ.filter fun t : S3 ↦ diffOpBool φ t.1 t.2.1 t.2.2 ≠ 0) ⊆
        ((((E1 ∪ E2) ∪ E3) ∪ E4) ∪ E5) ∪ E6 := by
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      simp only [E1, E2, E3, E4, E5, E6, mem_union, mem_filter, mem_univ, true_and]
      by_contra h0
      push Not at h0
      rcases h0 with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ht (hgood_zero t h1 h2 h3 h4 h5 h6)
    have hcard_le : (univ.filter fun t : S3 ↦ diffOpBool φ t.1 t.2.1 t.2.2 ≠ 0).card ≤
        E1.card + E2.card + E3.card + E4.card + E5.card + E6.card := by
      have h0 := Finset.card_le_card hcov
      have u1 := Finset.card_union_le ((((E1 ∪ E2) ∪ E3) ∪ E4) ∪ E5) E6
      have u2 := Finset.card_union_le (((E1 ∪ E2) ∪ E3) ∪ E4) E5
      have u3 := Finset.card_union_le ((E1 ∪ E2) ∪ E3) E4
      have u4 := Finset.card_union_le (E1 ∪ E2) E3
      have u5 := Finset.card_union_le E1 E2
      omega
    -- Compute cardinalities of `E1, E2, E3, E4, E6` via bijections.
    have hE1 : E1.card = Fintype.card ((ι → Bool) × (ι → Bool)) * (univ.filter weakMaj).card := by
      let e : S3 ≃ ((ι → Bool) × (ι → Bool)) × (ι → Bool) :=
        { toFun := fun t ↦ ((t.1, t.2.2), t.2.1)
          invFun := fun s ↦ (s.1.1, s.2, s.1.2)
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      exact card_filter_equiv_snd e weakMaj
    have hE2 : E2.card = Fintype.card ((ι → Bool) × (ι → Bool)) * (univ.filter weakMaj).card := by
      let e : S3 ≃ ((ι → Bool) × (ι → Bool)) × (ι → Bool) :=
        { toFun := fun t ↦ ((t.1, t.2.1), t.2.2)
          invFun := fun s ↦ (s.1.1, s.1.2, s.2)
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      exact card_filter_equiv_snd e weakMaj
    have hE3 : E3.card = E1.card := by
      let e : S3 ≃ S3 :=
        { toFun := fun t ↦ (t.1, mixBool t.1 t.2.1 t.2.2, mixBool t.1 t.2.2 t.2.1)
          invFun := fun t ↦ (t.1, mixBool t.1 t.2.1 t.2.2, mixBool t.1 t.2.2 t.2.1)
          left_inv := fun ⟨π, x, y⟩ ↦ by ext i <;> cases h : π i <;> simp [h]
          right_inv := fun ⟨π, x, y⟩ ↦ by ext i <;> cases h : π i <;> simp [h] }
      exact card_filter_equiv e (fun t ↦ weakMaj t.2.1)
    have hE4 : E4.card = E2.card := by
      let e : S3 ≃ S3 :=
        { toFun := fun t ↦ (t.1, mixBool t.1 t.2.1 t.2.2, mixBool t.1 t.2.2 t.2.1)
          invFun := fun t ↦ (t.1, mixBool t.1 t.2.1 t.2.2, mixBool t.1 t.2.2 t.2.1)
          left_inv := fun ⟨π, x, y⟩ ↦ by ext i <;> cases h : π i <;> simp [h]
          right_inv := fun ⟨π, x, y⟩ ↦ by ext i <;> cases h : π i <;> simp [h] }
      exact card_filter_equiv e (fun t ↦ weakMaj t.2.2)
    have hE6 : E6.card = Fintype.card ((ι → Bool) × (ι → Bool)) * (univ.filter A₄).card := by
      let e : S3 ≃ ((ι → Bool) × (ι → Bool)) × (ι → Bool) :=
        { toFun := fun t ↦ ((t.2.1, t.2.2), t.1)
          invFun := fun s ↦ (s.2, s.1.1, s.1.2)
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      exact card_filter_equiv_snd e A₄
    -- Apply Claim 10, Lemma 7(iii), and Lemma 7(iv).
    have hwm_raw := claim10_strong_majority f hρ
    unfold weakMajMeasure at hwm_raw
    dsimp only at hwm_raw
    have hwm : ((univ.filter weakMaj).card : ℝ) / N ≤ boolRejectProb f / 12 := by
      convert hwm_raw using 2
    have hl7iii := lemma7_iii BAD
    have hl7iv := lemma7_iv BAD
    dsimp only at hl7iii hl7iv
    rw [hρ_eq] at hl7iii hl7iv
    have hρ0 : 0 ≤ boolRejectProb f := boolRejectProb_nonneg f
    have hA3_bd : ((univ.filter A₃).card : ℝ) / N ^ 3 ≤ boolRejectProb f / 12 := by
      have hstep : ((univ.filter A₃).card : ℝ) / N ^ 3 ≤
          (7 : ℝ) ^ 2 * boolRejectProb f ^ ((11 : ℝ) / 10) := hl7iii.1.trans hl7iii.2
      have hsplit : boolRejectProb f ^ ((11 : ℝ) / 10) =
          boolRejectProb f * boolRejectProb f ^ ((1 : ℝ) / 10) := by
        by_cases hz : boolRejectProb f = 0
        · rw [hz, Real.zero_rpow (by norm_num), zero_mul]
        · rw [← Real.rpow_one_add' hρ0 (by norm_num)]
          norm_num
      have h10 : boolRejectProb f ^ ((1 : ℝ) / 10) ≤ 1 / (10 : ℝ) ^ 3 := by
        have h1 := Real.rpow_le_rpow hρ0 hρ.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
        refine h1.trans_eq ?_
        unfold boolSoundnessEta
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (10 : ℝ) 30,
          ← Real.rpow_mul (by norm_num), one_div]
        norm_num
      rw [hsplit] at hstep
      calc ((univ.filter A₃).card : ℝ) / N ^ 3
          ≤ (7 : ℝ) ^ 2 * (boolRejectProb f * boolRejectProb f ^ ((1 : ℝ) / 10)) := hstep
        _ ≤ (7 : ℝ) ^ 2 * (boolRejectProb f * (1 / (10 : ℝ) ^ 3)) := by nlinarith [h10, hρ0]
        _ ≤ boolRejectProb f / 12 := by nlinarith [hρ0]
    have hA4_bd : ((univ.filter A₄).card : ℝ) / N ≤ boolRejectProb f / 12 := by
      have hsplit : boolRejectProb f ^ ((4 : ℝ) / 3) =
          boolRejectProb f * boolRejectProb f ^ ((1 : ℝ) / 3) := by
        by_cases hz : boolRejectProb f = 0
        · rw [hz, Real.zero_rpow (by norm_num), zero_mul]
        · rw [← Real.rpow_one_add' hρ0 (by norm_num)]
          norm_num
      have h3 : boolRejectProb f ^ ((1 : ℝ) / 3) ≤ 1 / (10 : ℝ) ^ 10 := by
        have h1 := Real.rpow_le_rpow hρ0 hρ.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
        refine h1.trans_eq ?_
        unfold boolSoundnessEta
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (10 : ℝ) 30,
          ← Real.rpow_mul (by norm_num), one_div]
        norm_num
      rw [hsplit] at hl7iv
      calc ((univ.filter A₄).card : ℝ) / N
          ≤ (7 : ℝ) ^ 2 * (boolRejectProb f * boolRejectProb f ^ ((1 : ℝ) / 3)) := hl7iv
        _ ≤ (7 : ℝ) ^ 2 * (boolRejectProb f * (1 / (10 : ℝ) ^ 10)) := by nlinarith [h3, hρ0]
        _ ≤ boolRejectProb f / 12 := by nlinarith [hρ0]
    -- Combine all 6 bounds: `4 * (ρ/12) + ρ/12 + ρ/12 = ρ/2`.
    rw [boolRejectProb_eq]
    have hnat := Nat.cast_le (α := ℝ).mpr hcard_le
    rw [hE3, hE4, hE1, hE2, hE6] at hnat
    simp only [Nat.cast_add, Nat.cast_mul, Fintype.card_prod] at hnat
    have hdiv := div_le_div_of_nonneg_right hnat (by positivity : (0 : ℝ) ≤ N ^ 3)
    have hNne : N ≠ 0 := hNpos.ne'
    have hsimp :
        (N * N * ((univ.filter weakMaj).card : ℝ) + N * N * ((univ.filter weakMaj).card : ℝ) +
          N * N * ((univ.filter weakMaj).card : ℝ) + N * N * ((univ.filter weakMaj).card : ℝ) +
          ((univ.filter A₃).card : ℝ) + N * N * ((univ.filter A₄).card : ℝ)) / N ^ 3 =
        4 * (((univ.filter weakMaj).card : ℝ) / N) +
          ((univ.filter A₃).card : ℝ) / N ^ 3 +
          ((univ.filter A₄).card : ℝ) / N := by
      field_simp
      ring
    change ((univ.filter fun t : S3 ↦ diffOpBool φ t.1 t.2.1 t.2.2 ≠ 0).card : ℝ) / N ^ 3 ≤ _
    rw [hsimp] at hdiv
    linarith [hdiv, hwm, hA3_bd, hA4_bd]
  exact ⟨hpart1, hpart2⟩

omit [DecidableEq ι] in
/-- **Proposition 5 (Soundness on `{0, 1}^n`)**: for every function `f : (ι → Bool) → G` into an
arbitrary abelian group `G`,
`boolRejectProb f ≥ min (boolDirectSumDist f / 4) boolSoundnessEta`. -/
theorem proposition5_bool_soundness (f : (ι → Bool) → G) :
    min (boolDirectSumDist f / 4) boolSoundnessEta ≤ boolRejectProb f := by
  by_cases hρ : boolRejectProb f < boolSoundnessEta
  · refine min_le_of_left_le ?_
    classical
    -- Strong induction on the natural-number numerator `k = |{(π, x, y) | D_f(π; x, y) ≠ 0}|`.
    suffices ∀ (k : ℕ) (h : (ι → Bool) → G),
        (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          diffOpBool h t.1 t.2.1 t.2.2 ≠ 0).card = k →
        boolRejectProb h < boolSoundnessEta →
        boolDirectSumDist h ≤ 4 * boolRejectProb h by
      have hbd := this _ f rfl hρ
      linarith
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro h hk hρh
      by_cases hk0 : k = 0
      · have hzero : boolRejectProb h = 0 := by
          rw [boolRejectProb_eq]
          have hcard0 : (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
              diffOpBool h t.1 t.2.1 t.2.2 ≠ 0).card = 0 := by
            convert hk.trans hk0
          rw [hcard0]
          simp
        have hds : IsDirectSum h := (boolRejectProb_eq_zero_iff h).mp hzero
        have hd0 : boolDirectSumDist h ≤ 0 := by
          rw [boolDirectSumDist_eq_directSumDist_uniform]
          calc directSumDist (fun _ : ι ↦ uniformBoolPMF) h
              ≤ probDist (fun _ : ι ↦ uniformBoolPMF) h h :=
                directSumDist_le_of_isDirectSum _ h h hds
            _ = 0 := probDist_self _ h
        linarith
      · have hstep := lemma6_iterative_decoding h hρh
        let φ := pluralityDecoder h
        have hρφ_lt : boolRejectProb φ < boolSoundnessEta := by
          have hnn := boolRejectProb_nonneg h
          linarith [hstep.2]
        -- Show the numerator strictly decreases (`k' < k`).
        let k' : ℕ :=
          (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            diffOpBool φ t.1 t.2.1 t.2.2 ≠ 0).card
        have hk'_lt : k' < k := by
          have hden : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) ^ 3 := by positivity
          have h2 : (k' : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3) ≤
              ((k : ℝ) / ((Fintype.card (ι → Bool) : ℝ) ^ 3)) / 2 := by
            have h2' := hstep.2
            rw [boolRejectProb_eq, boolRejectProb_eq] at h2'
            have hk_eq : (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
                diffOpBool h t.1 t.2.1 t.2.2 ≠ 0).card = k := by convert hk
            have hk'_eq : (univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
                diffOpBool φ t.1 t.2.1 t.2.2 ≠ 0).card = k' := by convert rfl
            simpa only [hk_eq, hk'_eq] using h2'
          have hmul : (k' : ℝ) ≤ (k : ℝ) / 2 := by
            have h3 := (div_le_iff₀ hden).mp h2
            have h4 : ((k : ℝ) / (Fintype.card (ι → Bool) : ℝ) ^ 3) / 2 *
                (Fintype.card (ι → Bool) : ℝ) ^ 3 = (k : ℝ) / 2 := by
              field_simp
            linarith
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          exact Nat.cast_lt (α := ℝ).mp (by linarith)
        have hih := ih k' hk'_lt φ rfl hρφ_lt
        -- Triangle inequality: `δ(h) ≤ boolDist h φ + δ(φ)`.
        rw [boolDirectSumDist_eq_directSumDist_uniform] at hih ⊢
        obtain ⟨g, hg, hdist_g⟩ := exists_isDirectSum_probDist_eq (fun _ : ι ↦ uniformBoolPMF) φ
        have htri : directSumDist (fun _ : ι ↦ uniformBoolPMF) h ≤
            boolDist h φ + directSumDist (fun _ : ι ↦ uniformBoolPMF) φ := by
          rw [boolDist_eq_probDist_uniform, ← hdist_g]
          exact (directSumDist_le_of_isDirectSum _ h g hg).trans (probDist_triangle _ h φ g)
        linarith [htri, hstep.1, hstep.2, hih]
  · exact min_le_of_right_le (not_lt.mp hρ)

end IterativeDecoding

end Papers.lipics_icalp_2021_33
