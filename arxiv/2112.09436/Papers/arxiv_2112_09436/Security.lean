module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian van Daalen, Inigo Bermejo, Lianne
   Ippel, Andre Dekker, "Privacy preserving n-party scalar product protocol", arXiv:2112.09436,
   https://arxiv.org/abs/2112.09436, DOI: https://doi.org/10.1109/TPDS.2023.3238768. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2112_09436.Defs
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_09436.AlgebraicCorrectness

/-!
# Semi-Honest Privacy of the $2$-Party Protocol and Collusion Attack

Formalizes the probabilistic execution, perfect single-party semi-honest privacy (Goldreich
joint view-and-output simulation), and semi-honest collusion vulnerability from Sections 2.1
and 3.1 of van Daalen, Ippel, Dekker, and Bermejo,
*Privacy Preserving $n$-Party Scalar Product Protocol* (`arXiv:2112.09436`, `main.tex:191–201,
323–338`), over Mathlib's `PMF` monad.

## Main definitions

* `Papers.arxiv_2112_09436.uniformPMF`, `Papers.arxiv_2112_09436.mapPMF`:
  uniform `PMF` on any finite nonempty type and deterministic pushforward along `PMF.bind`.
* `Papers.arxiv_2112_09436.DuZhanAliceView`, `Papers.arxiv_2112_09436.DuZhanBobView`,
  `Papers.arxiv_2112_09436.DuZhanMerlinView`: exact party view structures for the $2$-party
  Du–Zhan protocol (Section 2.1, `main.tex:193–199`).
* `Papers.arxiv_2112_09436.duZhanExecDist`: joint distribution over `(aliceView, bobView,
  merlinView, output)` under uniform commodity-server randomness and uniform Bob blinding `v₂`.
* `Papers.arxiv_2112_09436.duZhanAliceSim`, `Papers.arxiv_2112_09436.duZhanBobSim`:
  perfect single-party semi-honest simulators for Alice and Bob.
* `Papers.arxiv_2112_09436.collusionRecoverDiag`,
  `Papers.arxiv_2112_09436.collusionRecoverVec`: deterministic recovery of another party's
  private data when a semi-honest party cooperates with Merlin (Section 3.1, `main.tex:331`).

## Main results

* `Papers.arxiv_2112_09436.uniformPMF_map_bijective`: invariance of `uniformPMF` pushforwards
  under bijections between finite nonempty types.
* `Papers.arxiv_2112_09436.duZhanExecDist_correct`: on every execution in the support of
  `duZhanExecDist`, Bob outputs `dotProduct A B` (`main.tex:198`).
* `Papers.arxiv_2112_09436.duZhan_alice_perfectly_simulatable`,
  `Papers.arxiv_2112_09436.duZhan_bob_perfectly_simulatable`,
  `Papers.arxiv_2112_09436.duZhan_merlin_independent_of_inputs`: exact Goldreich joint
  view-and-output semi-honest privacy against Alice alone, Bob alone, and Merlin alone.
* `Papers.arxiv_2112_09436.collusion_attack_recovers_all_other_parties`,
  `Papers.arxiv_2112_09436.duZhan_collusion_recovers_partner`: deterministic recovery of any
  other party's private matrix/vector under party–Merlin collusion (`main.tex:331`).
-/

public section

namespace Papers.arxiv_2112_09436

open scoped ENNReal

/-! ### Finite uniform distributions and bijection relabeling on `PMF` -/

/-- The uniform probability mass function on a finite nonempty type `α`. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  ⟨fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹, by
    have h : ∑ _ : α, (Fintype.card α : ℝ≥0∞)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)
    exact h ▸ hasSum_fintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹)⟩

/-- Pointwise mass of `uniformPMF α` is `(Fintype.card α : ℝ≥0∞)⁻¹`. -/
theorem uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformPMF]
  rfl

/-- Every element of a finite nonempty type belongs to `(uniformPMF α).support`. -/
theorem mem_support_uniformPMF {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    a ∈ (uniformPMF α).support := by
  rw [PMF.mem_support_iff, uniformPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Pushforward of a `PMF` along a deterministic map `f : α → β`. -/
noncomputable def mapPMF {α β : Type*} (p : PMF α) (f : α → β) : PMF β :=
  p.bind (fun a ↦ PMF.pure (f a))

/-- Support characterization for `mapPMF`. -/
theorem mem_support_mapPMF_iff {α β : Type*} (p : PMF α) (f : α → β) (b : β) :
    b ∈ (mapPMF p f).support ↔ ∃ a ∈ p.support, f a = b := by
  simp only [mapPMF, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, eq_comm]

/-- Pointwise mass of `mapPMF p f` at `b` (for decidable equality on `β`). -/
theorem mapPMF_apply {α β : Type*} [DecidableEq β] (p : PMF α) (f : α → β) (b : β) :
    mapPMF p f b = ∑' a, p a * (if b = f a then 1 else 0) := by
  simp only [mapPMF, PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases h : b = f a <;> simp [h]

/-- Composition law for `mapPMF`. -/
theorem mapPMF_comp {α β γ : Type*} (p : PMF α) (f : α → β) (g : β → γ) :
    mapPMF (mapPMF p f) g = mapPMF p (g ∘ f) := by
  simp only [mapPMF, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- `mapPMF` commutes with `PMF.bind`. -/
theorem mapPMF_bind {α β γ : Type*} (p : PMF α) (f : α → PMF β) (g : β → γ) :
    mapPMF (p.bind f) g = p.bind (fun a ↦ mapPMF (f a) g) := by
  simp only [mapPMF, PMF.bind_bind]

/-- `mapPMF` on a constant function yields `PMF.pure`. -/
theorem mapPMF_const {α β : Type*} (p : PMF α) (b : β) :
    mapPMF p (fun _ ↦ b) = PMF.pure b := by
  simp only [mapPMF, PMF.bind_const]

/-- Product of two independent uniform distributions equals `uniformPMF (α × β)`. -/
theorem uniformPMF_bind_uniformPMF {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] {γ : Type*} (f : α → β → PMF γ) :
    ((uniformPMF α).bind fun a ↦ (uniformPMF β).bind fun b ↦ f a b) =
      (uniformPMF (α × β)).bind (fun p ↦ f p.1 p.2) := by
  ext c
  simp only [PMF.bind_apply, uniformPMF_apply, tsum_fintype, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr
      Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc]

/-- Pushing `uniformPMF` through a bijection `e : α → β` preserves the pushforward distribution. -/
theorem uniformPMF_map_bijective {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] {e : α → β} (he : Function.Bijective e)
    {g : β → γ} {g' : α → γ} (hg : ∀ a, g' a = g (e a)) :
    mapPMF (uniformPMF α) g' = mapPMF (uniformPMF β) g := by
  classical
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_of_bijective he
  ext c
  simp only [mapPMF_apply, uniformPMF_apply, tsum_fintype, hcard]
  refine Finset.sum_bij (fun a _ ↦ e a) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ he.1 h) (fun b _ ↦ ?_) (fun a _ ↦ ?_)
  · obtain ⟨a, rfl⟩ := he.2 b
    exact ⟨a, Finset.mem_univ a, rfl⟩
  · rw [hg a]

/-! ### Section 2.1: $2$-party Du–Zhan protocol views and execution distribution -/

/-- Complete view of Alice in the $2$-party Du–Zhan protocol (Section 2.1, `main.tex:193–199`):
her input `A`, commodity-server material `(R_a, r_a)`, Bob's masked vector $\hat{B} = B + R_b$,
and Bob's scalar message $u = \hat{A} \cdot B + r_b - v_2$. -/
@[ext] structure DuZhanAliceView (q m : ℕ) where
  /-- Alice's private input vector `A`. -/
  inputA : Fin m → ZMod q
  /-- Random mask vector `R_a` received from Merlin. -/
  maskRa : Fin m → ZMod q
  /-- Additive scalar share `r_a` received from Merlin. -/
  shareRa : ZMod q
  /-- Masked vector `B + R_b` received from Bob. -/
  msgBhat : Fin m → ZMod q
  /-- Scalar message `u` received from Bob in Step 3. -/
  msgU : ZMod q

/-- Complete view of Bob in the $2$-party Du–Zhan protocol (Section 2.1, `main.tex:193–199`):
his input `B`, private coin `v₂`, commodity-server material `(R_b, r_b)`, Alice's masked
vector $\hat{A} = A + R_a$, and Alice's scalar message $v_1 = u - R_a \cdot \hat{B} + r_a$. -/
@[ext] structure DuZhanBobView (q m : ℕ) where
  /-- Bob's private input vector `B`. -/
  inputB : Fin m → ZMod q
  /-- Bob's private blinding scalar `v₂`. -/
  coinV2 : ZMod q
  /-- Random mask vector `R_b` received from Merlin. -/
  maskRb : Fin m → ZMod q
  /-- Additive scalar share `r_b` received from Merlin. -/
  shareRb : ZMod q
  /-- Masked vector `A + R_a` received from Alice. -/
  msgAhat : Fin m → ZMod q
  /-- Scalar message `v₁` received from Alice in Step 4. -/
  msgV1 : ZMod q

/-- Complete view of the semi-honest commodity server Merlin in the $2$-party Du–Zhan protocol
(Section 2.1, Step 1, `main.tex:194`): the generated masks `(R_a, R_b)` and shares `(r_a, r_b)`.
-/
@[ext] structure DuZhanMerlinView (q m : ℕ) where
  /-- Mask vector `R_a` sent to Alice. -/
  maskRa : Fin m → ZMod q
  /-- Mask vector `R_b` sent to Bob. -/
  maskRb : Fin m → ZMod q
  /-- Share `r_a` sent to Alice. -/
  shareRa : ZMod q
  /-- Share `r_b` sent to Bob. -/
  shareRb : ZMod q

/-- Deterministic transcript-and-output map of the $2$-party Du–Zhan protocol from inputs
`(A, B)` and randomness `(Ra, Rb, ra, v₂)`, setting `rb = Ra · Rb - ra` so
`ra + rb = Ra · Rb`. -/
def duZhanTranscript {q m : ℕ} (A B Ra Rb : Fin m → ZMod q) (ra v₂ : ZMod q) :
    DuZhanAliceView q m × DuZhanBobView q m × DuZhanMerlinView q m × ZMod q :=
  let rb := dotProduct Ra Rb - ra
  let Ahat := A + Ra
  let Bhat := B + Rb
  let u := duZhanStep3 A B Ra rb v₂
  let v₁ := duZhanStep4 A B Ra Rb ra rb v₂
  let out := duZhanOutput A B Ra Rb ra rb v₂
  (⟨A, Ra, ra, Bhat, u⟩, ⟨B, v₂, Rb, rb, Ahat, v₁⟩, ⟨Ra, Rb, ra, rb⟩, out)

/-- Joint probability distribution of all party views and Bob's output in an execution of the
$2$-party Du–Zhan protocol over `ZMod q` with uniform independent `(Ra, Rb, ra, v₂)`
(Section 2.1, `main.tex:193–199`). -/
noncomputable def duZhanExecDist (q m : ℕ) [NeZero q] (A B : Fin m → ZMod q) :
    PMF (DuZhanAliceView q m × DuZhanBobView q m × DuZhanMerlinView q m × ZMod q) :=
  mapPMF (uniformPMF ((Fin m → ZMod q) × (Fin m → ZMod q) × ZMod q × ZMod q))
    (fun r ↦ duZhanTranscript A B r.1 r.2.1 r.2.2.1 r.2.2.2)

/-- **Output Correctness of `duZhanExecDist`** (Section 2.1, `main.tex:198`):
every execution in the support of `duZhanExecDist q m A B` outputs `dotProduct A B`. -/
theorem duZhanExecDist_correct (q m : ℕ) [NeZero q] (A B : Fin m → ZMod q)
    {res : DuZhanAliceView q m × DuZhanBobView q m × DuZhanMerlinView q m × ZMod q}
    (hres : res ∈ (duZhanExecDist q m A B).support) :
    res.2.2.2 = dotProduct A B := by
  rw [duZhanExecDist, mem_support_mapPMF_iff] at hres
  rcases hres with ⟨⟨Ra, Rb, ra, v₂⟩, _, rfl⟩
  exact duZhan_correct A B Ra Rb ra (dotProduct Ra Rb - ra) v₂ (by ring)

/-! ### Perfect single-party semi-honest privacy (Goldreich joint view-and-output) -/

/-- Single-party semi-honest simulator for Alice: given only Alice's input `A`, samples uniform
independent `(Ra, Bhat, ra, u)`. -/
noncomputable def duZhanAliceSim (q m : ℕ) [NeZero q] (A : Fin m → ZMod q) :
    PMF (DuZhanAliceView q m) :=
  mapPMF (uniformPMF ((Fin m → ZMod q) × (Fin m → ZMod q) × ZMod q × ZMod q))
    (fun r ↦ ⟨A, r.1, r.2.2.1, r.2.1, r.2.2.2⟩)

/-- Single-party semi-honest simulator for Bob: given only Bob's input `B` and the scalar product
output `out`, samples uniform independent `(Rb, Ahat, rb, v₂)` and sets `v₁ := out - v₂`. -/
noncomputable def duZhanBobSim (q m : ℕ) [NeZero q] (B : Fin m → ZMod q) (out : ZMod q) :
    PMF (DuZhanBobView q m) :=
  mapPMF (uniformPMF ((Fin m → ZMod q) × (Fin m → ZMod q) × ZMod q × ZMod q))
    (fun r ↦ ⟨B, r.2.2.2, r.1, r.2.2.1, r.2.1, out - r.2.2.2⟩)

/-- **Perfect Semi-Honest Privacy Against Alice** (Section 2.1, `main.tex:191–200`):
for all inputs `(A, B)`, the ideal joint distribution of `(duZhanAliceSim A, A · B)` equals the
real joint distribution of `(aliceView, output)` in `duZhanExecDist`. -/
theorem duZhan_alice_perfectly_simulatable (q m : ℕ) [NeZero q] (A B : Fin m → ZMod q) :
    mapPMF (duZhanAliceSim q m A) (fun vA ↦ (vA, dotProduct A B)) =
      mapPMF (duZhanExecDist q m A B) (fun r ↦ (r.1, r.2.2.2)) := by
  rw [duZhanAliceSim, duZhanExecDist, mapPMF_comp, mapPMF_comp]
  symm
  let e : (Fin m → ZMod q) × (Fin m → ZMod q) × ZMod q × ZMod q →
      (Fin m → ZMod q) × (Fin m → ZMod q) × ZMod q × ZMod q :=
    fun ⟨Ra, Rb, ra, v₂⟩ ↦
      (Ra, B + Rb, ra, duZhanStep3 A B Ra (dotProduct Ra Rb - ra) v₂)
  have hbij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨Ra, Rb, ra, v₂⟩ ⟨Ra', Rb', ra', v₂'⟩ h
      simp only [e, Prod.mk.injEq, duZhanStep3_eq] at h
      rcases h with ⟨rfl, hRb, rfl, hu⟩
      have hRb' : Rb = Rb' := add_left_cancel hRb
      subst hRb'
      have hv : v₂ = v₂' := sub_right_inj.mp hu
      subst hv
      rfl
    · rintro ⟨Ra, Bhat, ra, u⟩
      refine ⟨(Ra, Bhat - B, ra,
        dotProduct (A + Ra) B + (dotProduct Ra (Bhat - B) - ra) - u), ?_⟩
      simp only [e, Prod.mk.injEq, duZhanStep3_eq, true_and]
      refine ⟨?_, ?_⟩
      · ext k; simp
      · ring
  refine uniformPMF_map_bijective hbij ?_
  rintro ⟨Ra, Rb, ra, v₂⟩
  simp only [Function.comp_def, duZhanTranscript, e]
  refine Prod.ext rfl ?_
  exact duZhan_correct A B Ra Rb ra (dotProduct Ra Rb - ra) v₂ (by ring)

/-- **Perfect Semi-Honest Privacy Against Bob** (Section 2.1, `main.tex:191–200`):
for all inputs `(A, B)`, the ideal joint distribution of `(duZhanBobSim B (A · B), A · B)`
equals the real joint distribution of `(bobView, output)` in `duZhanExecDist`. -/
theorem duZhan_bob_perfectly_simulatable (q m : ℕ) [NeZero q] (A B : Fin m → ZMod q) :
    mapPMF (duZhanBobSim q m B (dotProduct A B)) (fun vB ↦ (vB, dotProduct A B)) =
      mapPMF (duZhanExecDist q m A B) (fun r ↦ (r.2.1, r.2.2.2)) := by
  rw [duZhanBobSim, duZhanExecDist, mapPMF_comp, mapPMF_comp]
  symm
  let e : (Fin m → ZMod q) × (Fin m → ZMod q) × ZMod q × ZMod q →
      (Fin m → ZMod q) × (Fin m → ZMod q) × ZMod q × ZMod q :=
    fun ⟨Ra, Rb, ra, v₂⟩ ↦ (Rb, A + Ra, dotProduct Ra Rb - ra, v₂)
  have hbij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨Ra, Rb, ra, v₂⟩ ⟨Ra', Rb', ra', v₂'⟩ h
      simp only [e, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hRa, hra, rfl⟩
      have hRa' : Ra = Ra' := add_left_cancel hRa
      subst hRa'
      have hra' : ra = ra' := sub_right_inj.mp hra
      subst hra'
      rfl
    · rintro ⟨Rb, Ahat, rb, v₂⟩
      refine ⟨(Ahat - A, Rb, dotProduct (Ahat - A) Rb - rb, v₂), ?_⟩
      simp only [e, Prod.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩
      · ext k; simp
      · ring
  refine uniformPMF_map_bijective hbij ?_
  rintro ⟨Ra, Rb, ra, v₂⟩
  simp only [Function.comp_def, duZhanTranscript, e]
  have hshare : ra + (dotProduct Ra Rb - ra) = dotProduct Ra Rb := by ring
  refine Prod.ext ?_ (duZhan_correct A B Ra Rb ra (dotProduct Ra Rb - ra) v₂ hshare)
  refine DuZhanBobView.ext rfl rfl rfl rfl rfl ?_
  exact duZhan_step4_eq A B Ra Rb ra (dotProduct Ra Rb - ra) v₂ hshare

/-- **Perfect Privacy Against Merlin Alone** (Section 3.1, `main.tex:331`):
Merlin's view in `duZhanExecDist` is completely independent of Alice's and Bob's private
inputs `(A, B)`. -/
theorem duZhan_merlin_independent_of_inputs (q m : ℕ) [NeZero q]
    (A₁ B₁ A₂ B₂ : Fin m → ZMod q) :
    mapPMF (duZhanExecDist q m A₁ B₁) (fun r ↦ r.2.2.1) =
      mapPMF (duZhanExecDist q m A₂ B₂) (fun r ↦ r.2.2.1) := by
  rw [duZhanExecDist, duZhanExecDist, mapPMF_comp, mapPMF_comp]
  rfl

/-- Zero distinguishing advantage against Alice alone or Bob alone for every randomized
Boolean distinguisher `D`. -/
theorem duZhan_distinguisher_eq (q m : ℕ) [NeZero q] (A B : Fin m → ZMod q)
    (D_A : DuZhanAliceView q m × ZMod q → PMF Bool)
    (D_B : DuZhanBobView q m × ZMod q → PMF Bool) :
    (mapPMF (duZhanAliceSim q m A) (fun vA ↦ (vA, dotProduct A B))).bind D_A =
        (mapPMF (duZhanExecDist q m A B) (fun r ↦ (r.1, r.2.2.2))).bind D_A ∧
      (mapPMF (duZhanBobSim q m B (dotProduct A B)) (fun vB ↦ (vB, dotProduct A B))).bind D_B =
        (mapPMF (duZhanExecDist q m A B) (fun r ↦ (r.2.1, r.2.2.2))).bind D_B :=
  ⟨congrArg (·.bind D_A) (duZhan_alice_perfectly_simulatable q m A B),
   congrArg (·.bind D_B) (duZhan_bob_perfectly_simulatable q m A B)⟩

/-! ### Section 3.1: Collusion attack between a semi-honest party and Merlin (`main.tex:331`) -/

/-- Collusion recovery of a victim's diagonal matrix $\mathbf{D}_x$ from the broadcast masked
matrix $\hat{\mathbf{D}}_x = \mathbf{D}_x + \mathbf{R}_x$ (held by every other party) and
Merlin's random matrix $\mathbf{R}_x$ (Section 3.1, `main.tex:331`). -/
def collusionRecoverDiag {ι R : Type*} [Sub R] (Mhat Rmat : Matrix ι ι R) : Matrix ι ι R :=
  Mhat - Rmat

/-- Vector-level collusion recovery $\hat{D}_x - R_x = D_x$ (Section 3.1, `main.tex:331`). -/
def collusionRecoverVec {ι R : Type*} [Sub R] (Dhat Rvec : ι → R) : ι → R :=
  Dhat - Rvec

/-- **Collusion Attack Theorem** (Section 3.1, `main.tex:331`):
in the $n$-party protocol for any $n \ge 2$, any semi-honest data owner colluding with the
commodity server Merlin deterministically recovers every other party $x$'s exact private
diagonal matrix $\mathbf{D}_x$ and private vector $D_x$. -/
theorem collusion_attack_recovers_all_other_parties {ι R : Type*} [DecidableEq ι] [CommRing R]
    {n : ℕ} (D Rvec : Fin n → ι → R) (x : Fin n) :
    collusionRecoverDiag (maskedDiag D Rvec x) (Matrix.diagonal (Rvec x)) =
        Matrix.diagonal (D x) ∧
      collusionRecoverVec (D x + Rvec x) (Rvec x) = D x := by
  refine ⟨?_, ?_⟩
  · rw [collusionRecoverDiag, maskedDiag_eq_diagonal]
    have hadd : Matrix.diagonal (D x + Rvec x) = Matrix.diagonal (D x) + Matrix.diagonal (Rvec x) :=
      (Matrix.diagonal_add (D x) (Rvec x)).symm
    rw [hadd, add_sub_cancel_right]
  · rw [collusionRecoverVec, add_sub_cancel_right]

/-- Instantiation of the collusion attack on `duZhanExecDist`: in every execution in the support,
Alice + Merlin deterministically recover Bob's exact private vector `B`, and Bob + Merlin
deterministically recover Alice's exact private vector `A`. -/
theorem duZhan_collusion_recovers_partner (q m : ℕ) [NeZero q] (A B : Fin m → ZMod q)
    {res : DuZhanAliceView q m × DuZhanBobView q m × DuZhanMerlinView q m × ZMod q}
    (hres : res ∈ (duZhanExecDist q m A B).support) :
    collusionRecoverVec res.1.msgBhat res.2.2.1.maskRb = B ∧
      collusionRecoverVec res.2.1.msgAhat res.2.2.1.maskRa = A := by
  rw [duZhanExecDist, mem_support_mapPMF_iff] at hres
  rcases hres with ⟨⟨Ra, Rb, ra, v₂⟩, _, rfl⟩
  simp only [duZhanTranscript, collusionRecoverVec, add_sub_cancel_right, and_self]

/-- Unconditional non-degenerate witness for `duZhanExecDist` over `ZMod 5` in dimension $3$. -/
theorem duZhan_security_witness :
    let A : Fin 3 → ZMod 5 := ![1, 2, 3]
    let B : Fin 3 → ZMod 5 := ![2, 1, 3]
    ∃ res ∈ (duZhanExecDist 5 3 A B).support,
      res.2.2.2 = (3 : ZMod 5) ∧ dotProduct A B = (3 : ZMod 5) := by
  dsimp only
  have hne : ((duZhanExecDist 5 3 (![1, 2, 3] : Fin 3 → ZMod 5) ![2, 1, 3]).support).Nonempty :=
    PMF.support_nonempty _
  obtain ⟨res, hres⟩ := hne
  have hcorr := duZhanExecDist_correct 5 3 (![1, 2, 3] : Fin 3 → ZMod 5) ![2, 1, 3] hres
  have hdot : dotProduct (![1, 2, 3] : Fin 3 → ZMod 5) ![2, 1, 3] = (3 : ZMod 5) := by decide
  exact ⟨res, hres, hcorr.trans hdot, hdot⟩

end Papers.arxiv_2112_09436
