module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.Defs
import Papers.arxiv_2104_11808.AppendixA
import Papers.arxiv_2104_11808.Section5General

/-!
# Symmetric Ternary Relations and Strong Projectivity (Lemma C.14)

This module provides directed-walk helpers (`EdgePath`) and proves
`lem_symmetric_ternary_relation_and_strong_projectivity` (Lemma C.14): for a finite idempotent
simple algebra `𝒜` and a symmetric ternary subpower `R ≤ 𝒜^3` with full binary projections, either
`𝒜` is abelian or `{a ∈ A | R_a is linked}` is a nonempty strongly projective subuniverse of `𝒜`.
-/

namespace Papers.arxiv_2104_11808

universe u v

public section

/-! ### Path / Linkedness Helpers and Lemma C.14 -/

/-- Existence of a directed walk of exact length `m` in binary relation `E` from `y` to `z`. -/
@[expose] def EdgePath {A : Type v} (E : Set (A × A)) (m : ℕ) (y z : A) : Prop :=
  ∃ v : Fin (m + 1) → A, v 0 = y ∧ v ⟨m, Nat.lt_succ_self m⟩ = z ∧
    ∀ j : Fin m, (v j.castSucc, v j.succ) ∈ E

private theorem edgePath_succ_of_refl {A : Type v} {E : Set (A × A)}
    (hrefl : ∀ x : A, (x, x) ∈ E) {m : ℕ} {y z : A} (h : EdgePath E m y z) :
    EdgePath E (m + 1) y z := by
  obtain ⟨v, hv0, hvm, hvE⟩ := h
  refine ⟨fun i => if hi : i.1 ≤ m then v ⟨i.1, Nat.lt_succ_of_le hi⟩ else z, by simp [hv0],
    by simp, fun j => ?_⟩
  by_cases hj : j.1 < m
  · have h1 : j.castSucc.1 ≤ m := by simp [Fin.val_castSucc]; omega
    have h2 : j.succ.1 ≤ m := by simp [Fin.val_succ]; omega
    simp only [h1, h2, ↓reduceDIte]
    exact hvE ⟨j.1, hj⟩
  · have hjm : j.1 = m := by have := j.2; omega
    have h1 : j.castSucc.1 ≤ m := by simp [hjm]
    have h2 : ¬ j.succ.1 ≤ m := by simp [hjm]
    simp only [h1, h2, ↓reduceDIte]
    have hv_eq : v ⟨j.castSucc.1, Nat.lt_succ_of_le h1⟩ = z := by
      convert hvm using 1; congr 1; apply Fin.ext; simp [hjm]
    rw [hv_eq]; exact hrefl z

/-- In a reflexive binary relation `E`, walks can be padded to any greater length. -/
theorem edgePath_mono_of_refl {A : Type v} {E : Set (A × A)}
    (hrefl : ∀ x : A, (x, x) ∈ E) {m n : ℕ} (hmn : m ≤ n) {y z : A} (h : EdgePath E m y z) :
    EdgePath E n y z := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact h
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact h
    · exact edgePath_succ_of_refl hrefl (ih (by omega))

private theorem edgePath_trans {A : Type v} {E : Set (A × A)} {m₁ m₂ : ℕ} {x y z : A}
    (h1 : EdgePath E m₁ x y) (h2 : EdgePath E m₂ y z) :
    EdgePath E (m₁ + m₂) x z := by
  obtain ⟨v₁, hv₁0, hv₁m, hv₁E⟩ := h1
  obtain ⟨v₂, hv₂0, hv₂m, hv₂E⟩ := h2
  refine ⟨fun i => if hi : i.1 ≤ m₁ then v₁ ⟨i.1, Nat.lt_succ_of_le hi⟩
    else v₂ ⟨i.1 - m₁, by have := i.2; omega⟩, by simp [hv₁0], ?_, fun j => ?_⟩
  · by_cases hm₂ : m₂ = 0
    · subst hm₂; simp only [Nat.add_zero, le_refl, ↓reduceDIte]
      rw [hv₁m, ← hv₂0]; exact hv₂m
    · have hnot : ¬ (m₁ + m₂ ≤ m₁) := by omega
      simp only [hnot, ↓reduceDIte]
      convert hv₂m using 1; congr 1; apply Fin.ext; simp
  · by_cases hj : j.1 < m₁
    · have h1' : j.castSucc.1 ≤ m₁ := by simp [Fin.val_castSucc]; omega
      have h2' : j.succ.1 ≤ m₁ := by simp [Fin.val_succ]; omega
      simp only [h1', h2', ↓reduceDIte]
      exact hv₁E ⟨j.1, hj⟩
    · by_cases hjeq : j.1 = m₁
      · have h1' : j.castSucc.1 ≤ m₁ := by simp [hjeq]
        have h2' : ¬ j.succ.1 ≤ m₁ := by simp [hjeq]
        simp only [h1', h2', ↓reduceDIte]
        have hm2pos : 0 < m₂ := by have := j.2; omega
        have heq1 : v₁ ⟨j.castSucc.1, Nat.lt_succ_of_le h1'⟩ = v₂ (⟨0, hm2pos⟩ : Fin m₂).castSucc :=
          by rw [show (⟨0, hm2pos⟩ : Fin m₂).castSucc = 0 from rfl, hv₂0, ← hv₁m]
             congr 1; apply Fin.ext; simp [hjeq]
        have heq2 : v₂ ⟨j.succ.1 - m₁, by have := j.2; omega⟩ = v₂ (⟨0, hm2pos⟩ : Fin m₂).succ :=
          congrArg v₂ (Fin.ext (by simp [Fin.val_succ, hjeq]))
        rw [heq1, heq2]; exact hv₂E ⟨0, hm2pos⟩
      · have h1' : ¬ j.castSucc.1 ≤ m₁ := by simp [Fin.val_castSucc]; omega
        have h2' : ¬ j.succ.1 ≤ m₁ := by simp [Fin.val_succ]; omega
        simp only [h1', h2', ↓reduceDIte]
        have hjlt : j.1 - m₁ < m₂ := by have := j.2; omega
        have heq1 : v₂ ⟨j.castSucc.1 - m₁, by have := j.2; omega⟩ =
            v₂ (⟨j.1 - m₁, hjlt⟩ : Fin m₂).castSucc :=
          congrArg v₂ (Fin.ext (by simp [Fin.val_castSucc]))
        have heq2 : v₂ ⟨j.succ.1 - m₁, by have := j.2; omega⟩ =
            v₂ (⟨j.1 - m₁, hjlt⟩ : Fin m₂).succ :=
          congrArg v₂ (Fin.ext (by simp [Fin.val_succ]; omega))
        rw [heq1, heq2]; exact hv₂E ⟨j.1 - m₁, hjlt⟩

private theorem edgePath_symm {A : Type v} {E : Set (A × A)}
    (hsym : ∀ x y : A, (x, y) ∈ E → (y, x) ∈ E) {m : ℕ} {y z : A} (h : EdgePath E m y z) :
    EdgePath E m z y := by
  obtain ⟨v, hv0, hvm, hvE⟩ := h
  refine ⟨fun i => v ⟨m - i.1, by omega⟩, by simpa using hvm, by simpa using hv0, fun j => ?_⟩
  have hjlt : m - 1 - j.1 < m := by have := j.2; omega
  have hstep := hsym _ _ (hvE ⟨m - 1 - j.1, hjlt⟩)
  have heq1 : v ⟨m - j.castSucc.1, by omega⟩ = v (⟨m - 1 - j.1, hjlt⟩ : Fin m).succ :=
    congrArg v (Fin.ext (by simp [Fin.val_castSucc]; omega))
  have heq2 : v ⟨m - j.succ.1, by omega⟩ = v (⟨m - 1 - j.1, hjlt⟩ : Fin m).castSucc :=
    congrArg v (Fin.ext (by simp [Fin.val_succ]; omega))
  change (v ⟨m - j.castSucc.1, by omega⟩, v ⟨m - j.succ.1, by omega⟩) ∈ E
  rw [heq1, heq2]; exact hstep

/-- In a reflexive binary relation on a finite type, any walk can be shortened to length `|A|`. -/
theorem edgePath_le_card {A : Type v} [Fintype A] {E : Set (A × A)}
    (hrefl : ∀ x : A, (x, x) ∈ E) {m : ℕ} {y z : A} (h : EdgePath E m y z) :
    EdgePath E (Fintype.card A) y z := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hle : m ≤ Fintype.card A
    · exact edgePath_mono_of_refl hrefl hle h
    · obtain ⟨v, hv0, hvm, hvE⟩ := h
      have hnotinj : ¬ Function.Injective v := by
        intro hinj
        have hc := Fintype.card_le_of_injective v hinj
        rw [Fintype.card_fin] at hc; omega
      unfold Function.Injective at hnotinj; push Not at hnotinj
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
      have hex : ∃ i j : Fin (m + 1), i.1 < j.1 ∧ v i = v j := by
        rcases Nat.lt_or_gt.mp (fun h => hab_ne (Fin.ext h)) with hlt | hgt
        · exact ⟨a, b, hlt, hab_eq⟩
        · exact ⟨b, a, hgt, hab_eq.symm⟩
      obtain ⟨i, j, hij, hvij⟩ := hex
      let m' := m - (j.1 - i.1)
      have hm'_lt : m' < m := by have := j.2; omega
      refine ih m' hm'_lt ⟨fun r => if hr : r.1 ≤ i.1 then v ⟨r.1, by omega⟩
        else v ⟨r.1 + (j.1 - i.1), by have := r.2; omega⟩, by simp [hv0], ?_, fun r => ?_⟩
      · by_cases hi_eq : m' ≤ i.1
        · have hj_m : j.1 = m := by have := j.2; omega
          have hm'_i : m' = i.1 := by omega
          simp only [hi_eq, ↓reduceDIte]
          have h1 : v ⟨m', by omega⟩ = v i := by congr 1; apply Fin.ext; exact hm'_i
          have h2 : v j = z := by rw [← hvm]; congr 1; apply Fin.ext; exact hj_m
          exact h1.trans (hvij.trans h2)
        · simp only [hi_eq, ↓reduceDIte]
          rw [← hvm]; congr 1; apply Fin.ext; dsimp [m']; omega
      · by_cases hr : r.1 < i.1
        · have h1 : r.castSucc.1 ≤ i.1 := by simp [Fin.val_castSucc]; omega
          have h2 : r.succ.1 ≤ i.1 := by simp [Fin.val_succ]; omega
          simp only [h1, h2, ↓reduceDIte]
          exact hvE ⟨r.1, by have := j.2; omega⟩
        · by_cases hreq : r.1 = i.1
          · have h1 : r.castSucc.1 ≤ i.1 := by simp [hreq]
            have h2 : ¬ r.succ.1 ≤ i.1 := by simp [hreq]
            simp only [h1, h2, ↓reduceDIte]
            have hjlt : j.1 < m := by have := r.2; dsimp [m'] at this; omega
            have h1eq : v ⟨r.castSucc.1, by omega⟩ = v (⟨j.1, hjlt⟩ : Fin m).castSucc := by
              rw [show (⟨j.1, hjlt⟩ : Fin m).castSucc = j from Fin.ext rfl, ← hvij]
              congr 1; apply Fin.ext; simp [hreq]
            have h2eq : v ⟨r.succ.1 + (j.1 - i.1), by have := r.2; omega⟩ =
                v (⟨j.1, hjlt⟩ : Fin m).succ :=
              congrArg v (Fin.ext (by simp [Fin.val_succ, hreq]; omega))
            rw [h1eq, h2eq]; exact hvE ⟨j.1, hjlt⟩
          · have h1 : ¬ r.castSucc.1 ≤ i.1 := by simp [Fin.val_castSucc]; omega
            have h2 : ¬ r.succ.1 ≤ i.1 := by simp [Fin.val_succ]; omega
            simp only [h1, h2, ↓reduceDIte]
            have hlt : r.1 + (j.1 - i.1) < m := by have := r.2; dsimp [m'] at this; omega
            have h1eq : v ⟨r.castSucc.1 + (j.1 - i.1), by have := r.2; omega⟩ =
                v (⟨r.1 + (j.1 - i.1), hlt⟩ : Fin m).castSucc :=
              congrArg v (Fin.ext (by simp [Fin.val_castSucc]))
            have h2eq : v ⟨r.succ.1 + (j.1 - i.1), by have := r.2; omega⟩ =
                v (⟨r.1 + (j.1 - i.1), hlt⟩ : Fin m).succ :=
              congrArg v (Fin.ext (by simp [Fin.val_succ]; omega))
            rw [h1eq, h2eq]; exact hvE ⟨r.1 + (j.1 - i.1), hlt⟩

/-- Membership in the `k`-fold relational composition `relIterComp E k` is equivalent to an
`EdgePath` of length `k + 1`. -/
theorem mem_relIterComp_iff_edgePath {A : Type v} {E : Set (A × A)} :
    ∀ (k : ℕ) (y z : A), (y, z) ∈ relIterComp E k ↔ EdgePath E (k + 1) y z := by
  intro k
  induction k with
  | zero =>
    intro y z
    constructor
    · intro h
      refine ⟨![y, z], rfl, rfl, fun j => by fin_cases j; exact h⟩
    · rintro ⟨v, hv0, hv1, hvE⟩
      have h0 : v (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc = y := hv0
      have h1 : v (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ = z := hv1
      have := hvE ⟨0, Nat.zero_lt_one⟩
      rwa [h0, h1] at this
  | succ k ih =>
    intro y z
    constructor
    · rintro ⟨w, hkw, hwz⟩
      exact edgePath_trans ((ih y w).mp hkw)
        ⟨![w, z], rfl, rfl, fun j => by fin_cases j; exact hwz⟩
    · rintro ⟨v, hv0, hvm, hvE⟩
      refine ⟨v ⟨k + 1, by omega⟩, (ih y _).mpr ⟨fun i => v ⟨i.1, by have := i.2; omega⟩,
        hv0, rfl, fun j => hvE ⟨j.1, by have := j.2; omega⟩⟩, ?_⟩
      have hlast := hvE ⟨k + 1, Nat.lt_succ_self _⟩
      have hc : v (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)).castSucc =
          v ⟨k + 1, by omega⟩ := rfl
      have hs : v (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)).succ = z := hvm
      rwa [hc, hs] at hlast

/-- Lemma C.14 (`lem:symmetric_ternary_relation_and _strong_projectivity`): let `𝒜` be a finite
idempotent simple algebra and `R ≤ 𝒜^3` a symmetric ternary subpower whose projection onto each
pair of coordinates is full. For `a ∈ A`, let `R_a = {(x, y) | (a, x, y) ∈ R}`. Then either `𝒜`
is abelian or `{a ∈ A | R_a is linked}` is a nonempty strongly projective subuniverse of `𝒜`. -/
theorem lem_symmetric_ternary_relation_and_strong_projectivity
    {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hsimp : 𝒜.IsSimple)
    {R : Set (Fin 3 → A)} (hRsub : 𝒜.IsSubpower R)
    (hRsym : ∀ (σp : Equiv.Perm (Fin 3)) (t : Fin 3 → A), t ∈ R → t ∘ σp ∈ R)
    (hRfull : ∀ i j : Fin 3, i ≠ j → ∀ x y : A, ∃ t ∈ R, t i = x ∧ t j = y) :
    𝒜.IsAbelian ∨
      ∃ B : Set A, B = {a : A | IsLinked {p : A × A | ![a, p.1, p.2] ∈ R}} ∧
        B.Nonempty ∧ 𝒜.IsStronglyProjective B := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let Ra : A → Set (A × A) := fun a => {p | ![a, p.1, p.2] ∈ R}
  let Ea : A → Set (A × A) := fun a => relSub (Ra a) (Ra a)
  have hRa_sym : ∀ a x y : A, (x, y) ∈ Ra a → (y, x) ∈ Ra a := fun a x y h => by
    let sw : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have h1 := hRsym sw ![a, x, y] h
    change ![a, y, x] ∈ R
    convert h1 using 1; ext i; fin_cases i <;> rfl
  have hRa_sd : ∀ a : A, IsSubdirect₂ (Ra a) := fun a =>
    ⟨fun x => by
      obtain ⟨t, ht, ht0, ht1⟩ := hRfull 0 1 (by decide) a x
      refine ⟨t 2, ?_⟩
      change ![a, x, t 2] ∈ R
      convert ht using 1; ext i; fin_cases i <;> simp [ht0, ht1],
     fun y => by
      obtain ⟨t, ht, ht0, ht2⟩ := hRfull 0 2 (by decide) a y
      refine ⟨t 1, ?_⟩
      change ![a, t 1, y] ∈ R
      convert ht using 1; ext i; fin_cases i <;> simp [ht0, ht2]⟩
  have hEa_refl : ∀ a x : A, (x, x) ∈ Ea a := fun a x => by
    obtain ⟨w, hxw⟩ := (hRa_sd a).1 x
    exact ⟨w, hxw, hxw⟩
  have hEa_sym : ∀ a x y : A, (x, y) ∈ Ea a → (y, x) ∈ Ea a := fun a x y ⟨w, h1, h2⟩ =>
    ⟨w, h2, h1⟩
  let N := Fintype.card A
  let S : Set (Fin 3 → A) := {u | EdgePath (Ea (u 0)) (N + 1) (u 1) (u 2)}
  have hSsub : 𝒜.IsSubpower S := by
    intro s us hus
    choose vs hv0 hvm hvE using hus
    choose ws hw1 hw2 using fun r (j : Fin (N + 1)) => hvE r j
    refine ⟨fun i => 𝒜.interp s (fun r => vs r i), ?_, ?_, fun j => ?_⟩
    · change 𝒜.interp s (fun r => vs r 0) = 𝒜.interp s (fun r => us r 1)
      congr 1; funext r; exact hv0 r
    · change 𝒜.interp s (fun r => vs r ⟨N + 1, _⟩) = 𝒜.interp s (fun r => us r 2)
      congr 1; funext r; exact hvm r
    · refine ⟨𝒜.interp s (fun r => ws r j), ?_, ?_⟩
      · have hm := hRsub s (fun r => ![us r 0, vs r j.castSucc, ws r j]) (fun r => hw1 r j)
        change ![𝒜.interp s (fun r => us r 0), 𝒜.interp s (fun r => vs r j.castSucc),
          𝒜.interp s (fun r => ws r j)] ∈ R
        convert hm using 1; ext k; fin_cases k <;> rfl
      · have hm := hRsub s (fun r => ![us r 0, vs r j.succ, ws r j]) (fun r => hw2 r j)
        change ![𝒜.interp s (fun r => us r 0), 𝒜.interp s (fun r => vs r j.succ),
          𝒜.interp s (fun r => ws r j)] ∈ R
        convert hm using 1; ext k; fin_cases k <;> rfl
  let B : Set A := {a : A | IsLinked (Ra a)}
  -- For each `a`, `S_a` is a congruence of `𝒜`, hence `⊤` (iff `a ∈ B`) or `⊥` (`y = z`).
  have hSa_cong : ∀ a : A, ∃ θ : 𝒜.Congruence,
      ∀ y z : A, θ.rel y z ↔ ![a, y, z] ∈ S := by
    intro a
    refine ⟨{
      rel := fun y z => EdgePath (Ea a) (N + 1) y z
      iseqv := ⟨fun x => edgePath_mono_of_refl (hEa_refl a) (Nat.zero_le _)
          ⟨fun _ => x, rfl, rfl, fun j => Fin.elim0 j⟩,
        fun h => edgePath_symm (hEa_sym a) h,
        fun h1 h2 => edgePath_mono_of_refl (hEa_refl a) (Nat.le_succ N)
          (edgePath_le_card (hEa_refl a) (edgePath_trans h1 h2))⟩
      compat := fun s ys zs hyz => by
        have hm := hSsub s (fun r => ![a, ys r, zs r]) hyz
        have hval : (fun k => 𝒜.interp s (fun r => ![a, ys r, zs r] k)) =
            ![a, 𝒜.interp s ys, 𝒜.interp s zs] := by
          ext k; fin_cases k
          · exact hid s a
          · rfl
          · rfl
        rw [hval] at hm
        exact hm }, fun _ _ => Iff.rfl⟩
  have hB_iff : ∀ a : A, a ∈ B ↔ ∀ y z : A, ![a, y, z] ∈ S := by
    intro a
    have hfst : Prod.fst '' (Ra a) = Set.univ := by
      ext x; simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
        Set.mem_univ, iff_true]
      exact (hRa_sd a).1 x
    constructor
    · rintro ⟨k, hk⟩ y z
      have hmem : (y, z) ∈ relIterComp (Ea a) k := by
        rw [hk, hfst, Set.univ_prod_univ]; trivial
      exact edgePath_mono_of_refl (hEa_refl a) (Nat.le_succ N)
        (edgePath_le_card (hEa_refl a) ((mem_relIterComp_iff_edgePath k y z).mp hmem))
    · intro hall
      refine ⟨N, ?_⟩
      rw [hfst, Set.univ_prod_univ]
      ext ⟨y, z⟩; simp only [Set.mem_univ, iff_true]
      exact (mem_relIterComp_iff_edgePath N y z).mpr (hall y z)
  have hS_eq : S = {u : Fin 3 → A | u 0 ∈ B ∨ u 1 = u 2} := by
    ext u
    have hu : u = ![u 0, u 1, u 2] := by ext i; fin_cases i <;> rfl
    obtain ⟨θ, hθ⟩ := hSa_cong (u 0)
    rcases hsimp.2 θ with hbot | htop
    · have hnotB : u 0 ∉ B := fun hB => by
        obtain ⟨x, y, hxy⟩ := hsimp.1
        have hrel : θ.rel x y := (hθ x y).mpr ((hB_iff (u 0)).mp hB x y)
        rw [hbot] at hrel; exact hxy hrel
      constructor
      · intro huS
        rw [hu] at huS
        have hrel : θ.rel (u 1) (u 2) := (hθ (u 1) (u 2)).mpr huS
        rw [hbot] at hrel; exact Or.inr hrel
      · rintro (hB | heq)
        · exact (hnotB hB).elim
        · rw [hu]; exact (hθ (u 1) (u 2)).mp (by rw [hbot]; exact heq)
    · have hinB : u 0 ∈ B := (hB_iff (u 0)).mpr fun y z =>
        (hθ y z).mp (by rw [htop]; trivial)
      exact ⟨fun _ => Or.inl hinB, fun _ => by
        rw [hu]; exact (hθ (u 1) (u 2)).mp (by rw [htop]; trivial)⟩
  have hBsp : 𝒜.IsStronglyProjective B :=
    (prop_rel_descr_strong_blocking 𝒜 B).mpr (hS_eq ▸ hSsub)
  by_cases hBne : B.Nonempty
  · exact Or.inr ⟨B, rfl, hBne, hBsp⟩
  · left
    -- `B = ∅` ⇒ every `R_a` has `S_a = ⊥`, so `R` is strongly functional ⇒ `𝒜` is abelian!
    have hRsf : FinAlg.IsStronglyFunctional R := by
      refine ⟨hRfull, fun t₁ ht₁ t₂ ht₂ i j hij hi hj => ?_⟩
      have hcoord2 : ∀ u₁ u₂ : Fin 3 → A, u₁ ∈ R → u₂ ∈ R → u₁ 0 = u₂ 0 → u₁ 1 = u₂ 1 →
          u₁ 2 = u₂ 2 := by
        intro u₁ u₂ hu₁ hu₂ h0 h1
        have hpair : (u₁ 2, u₂ 2) ∈ Ea (u₁ 0) := by
          refine ⟨u₁ 1, hRa_sym (u₁ 0) (u₁ 1) (u₁ 2) ?_, hRa_sym (u₁ 0) (u₁ 1) (u₂ 2) ?_⟩
          · change ![u₁ 0, u₁ 1, u₁ 2] ∈ R; convert hu₁ using 1; ext k; fin_cases k <;> rfl
          · change ![u₁ 0, u₁ 1, u₂ 2] ∈ R
            convert hu₂ using 1; ext k; fin_cases k
            · exact h0
            · exact h1
            · rfl
        have huS : ![u₁ 0, u₁ 2, u₂ 2] ∈ S :=
          edgePath_mono_of_refl (hEa_refl (u₁ 0)) (Nat.succ_le_succ (Nat.zero_le N))
            ((mem_relIterComp_iff_edgePath 0 (u₁ 2) (u₂ 2)).mp hpair)
        rw [hS_eq] at huS
        rcases huS with hB | heq
        · exact (hBne ⟨u₁ 0, hB⟩).elim
        · exact heq
      have h01 : t₁ 0 = t₂ 0 → t₁ 1 = t₂ 1 → t₁ = t₂ := fun h0 h1 => by
        funext k; fin_cases k
        · exact h0
        · exact h1
        · exact hcoord2 t₁ t₂ ht₁ ht₂ h0 h1
      have h02 : t₁ 0 = t₂ 0 → t₁ 2 = t₂ 2 → t₁ = t₂ := fun h0 h2 => by
        let sw : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        have h1 : t₁ 1 = t₂ 1 := hcoord2 (t₁ ∘ sw) (t₂ ∘ sw)
          (hRsym sw t₁ ht₁) (hRsym sw t₂ ht₂) h0 h2
        exact h01 h0 h1
      have h12 : t₁ 1 = t₂ 1 → t₁ 2 = t₂ 2 → t₁ = t₂ := fun h1 h2 => by
        let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have h0 : t₁ 0 = t₂ 0 := hcoord2 (t₁ ∘ sw) (t₂ ∘ sw)
          (hRsym sw t₁ ht₁) (hRsym sw t₂ ht₂) h2 h1
        exact h01 h0 h1
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h01 hi hj
      · exact h02 hi hj
      · exact h01 hj hi
      · exact (hij rfl).elim
      · exact h12 hi hj
      · exact h02 hj hi
      · exact h12 hj hi
      · exact (hij rfl).elim
    have : Nonempty A := ⟨hsimp.1.exists_pair_ne.choose⟩
    exact prop_impliesAbelian hRsub hRsf

end

end Papers.arxiv_2104_11808
