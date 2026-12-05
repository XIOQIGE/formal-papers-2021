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
import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.AppendixA
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.AbelianFTA
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Hom.End
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Simple Abelian Taylor Algebras with a Strongly Functional Ternary Subpower

This module proves that every simple finite idempotent abelian Taylor algebra `𝒜` admitting a
strongly functional ternary subpower `T₀ ≤_sd 𝒜³` is an affine module
(`isAffineModule_of_simple_abelian_sf`), and therefore admits a `p`-ary cyclic term operation
for every prime `p > |A|`.

The proof combines:
1. Loop construction from `T₀` + Eckmann–Hilton via a transitive term operation (`AddCommGroup A`
   in which every term operation of `𝒜` is additive);
2. Simplicity ⇒ prime exponent `p₀`;
3. 6-ary Siggers term (`exists_siggers6_of_isTaylor`) + Pigeonhole nilpotence of finite nil
   semigroups ⇒ Mal'cev term operation `x - y + z`;
4. `isAffineModule_of_isAbelian_malcev` from `AbelianFTA`.
-/

namespace Papers.arxiv_2104_11808

universe u v

public section

private theorem exists_addCommGroup_of_sf_transitive {σ : AlgSignature.{u}} {A : Type v}
    [Finite A] [Nonempty A] {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent)
    {T₀ : Set (Fin 3 → A)} (hT₀sub : 𝒜.IsSubpower T₀) (hT₀sf : FinAlg.IsStronglyFunctional T₀)
    {m : ℕ} {t : (Fin m → A) → A} (ht : t ∈ 𝒜.clone.ops m) (htrans : IsTransitiveOp t) :
    ∃ _ : AddCommGroup A,
      ∀ {n : ℕ} {f : (Fin n → A) → A}, f ∈ 𝒜.clone.ops n →
        ∀ u v : Fin n → A,
          f (fun i => @HAdd.hAdd A A A _ (u i) (v i)) =
            @HAdd.hAdd A A A _ (f u) (f v) := by
  classical
  obtain ⟨e₀⟩ := ‹Nonempty A›
  have hq_ex : ∀ a b : A, ∃ c : A, ![a, b, c] ∈ T₀ := fun a b => by
    obtain ⟨x, hxT, hx0, hx1⟩ := hT₀sf.1 0 1 (by decide) a b
    refine ⟨x 2, ?_⟩
    convert hxT using 1
    ext i; fin_cases i
    · exact hx0.symm
    · exact hx1.symm
    · rfl
  choose q hq using hq_ex
  have hq_uniq : ∀ x ∈ T₀, x 2 = q (x 0) (x 1) := fun x hx =>
    congrFun (hT₀sf.2 x hx ![x 0, x 1, q (x 0) (x 1)] (hq (x 0) (x 1)) 0 1 (by decide) rfl rfl) 2
  have hq_inj1 : ∀ b : A, Function.Injective (fun a : A => q a b) := fun b a₁ a₂ heq =>
    congrFun (hT₀sf.2 ![a₁, b, q a₁ b] (hq a₁ b) ![a₂, b, q a₂ b] (hq a₂ b) 1 2 (by decide)
      rfl heq) 0
  have hq_inj2 : ∀ a : A, Function.Injective (fun b : A => q a b) := fun a b₁ b₂ heq =>
    congrFun (hT₀sf.2 ![a, b₁, q a b₁] (hq a b₁) ![a, b₂, q a b₂] (hq a b₂) 0 2 (by decide)
      rfl heq) 1
  let ρ : A ≃ A := Equiv.ofBijective (fun a => q a e₀)
    ⟨hq_inj1 e₀, Finite.injective_iff_surjective.mp (hq_inj1 e₀)⟩
  let lam : A ≃ A := Equiv.ofBijective (fun b => q e₀ b)
    ⟨hq_inj2 e₀, Finite.injective_iff_surjective.mp (hq_inj2 e₀)⟩
  let add : A → A → A := fun x y => q (ρ.symm x) (lam.symm y)
  let zero : A := q e₀ e₀
  have hρ_zero : ρ.symm zero = e₀ := ρ.injective (by rw [ρ.apply_symm_apply]; rfl)
  have hlam_zero : lam.symm zero = e₀ := lam.injective (by rw [lam.apply_symm_apply]; rfl)
  have hadd_zero : ∀ x : A, add x zero = x := fun x => by
    dsimp only [add]; rw [hlam_zero]; exact ρ.apply_symm_apply x
  have hzero_add : ∀ y : A, add zero y = y := fun y => by
    dsimp only [add]; rw [hρ_zero]; exact lam.apply_symm_apply y
  have hadd_f : ∀ {n : ℕ} {f : (Fin n → A) → A}, f ∈ 𝒜.clone.ops n →
      ∀ u v : Fin n → A, f (fun i => add (u i) (v i)) = add (f u) (f v) := by
    intro n f hf u v
    have hpoly := hT₀sub.isPolymorphism_termOp (FinAlg.mem_clone_iff.mp hf)
    have hfe0 : f (fun _ => e₀) = e₀ := (FinAlg.mem_clone_iff.mp hf).idempotent hid e₀
    have h1 : ![f (fun i => ρ.symm (u i)), e₀, f u] ∈ T₀ := by
      have hm := hpoly (fun i => ![ρ.symm (u i), e₀, u i]) (fun i => by
        have := hq (ρ.symm (u i)) e₀
        have heq : q (ρ.symm (u i)) e₀ = u i := ρ.apply_symm_apply (u i)
        rwa [heq] at this)
      convert hm using 1
      ext r; fin_cases r
      · rfl
      · exact hfe0.symm
      · rfl
    have h2 : ![e₀, f (fun i => lam.symm (v i)), f v] ∈ T₀ := by
      have hm := hpoly (fun i => ![e₀, lam.symm (v i), v i]) (fun i => by
        have := hq e₀ (lam.symm (v i))
        have heq : q e₀ (lam.symm (v i)) = v i := lam.apply_symm_apply (v i)
        rwa [heq] at this)
      convert hm using 1
      ext r; fin_cases r
      · exact hfe0.symm
      · rfl
      · rfl
    have h3 : ![f (fun i => ρ.symm (u i)), f (fun i => lam.symm (v i)),
        f (fun i => add (u i) (v i))] ∈ T₀ := by
      have hm := hpoly (fun i => ![ρ.symm (u i), lam.symm (v i), add (u i) (v i)])
        (fun i => hq (ρ.symm (u i)) (lam.symm (v i)))
      convert hm using 1
      ext r; fin_cases r <;> rfl
    have hρ_eq : f (fun i => ρ.symm (u i)) = ρ.symm (f u) := by
      apply ρ.injective
      change q (f (fun i => ρ.symm (u i))) e₀ = ρ (ρ.symm (f u))
      rw [ρ.apply_symm_apply]
      exact (hq_uniq _ h1).symm
    have hlam_eq : f (fun i => lam.symm (v i)) = lam.symm (f v) := by
      apply lam.injective
      change q e₀ (f (fun i => lam.symm (v i))) = lam (lam.symm (f v))
      rw [lam.apply_symm_apply]
      exact (hq_uniq _ h2).symm
    have h3eq := hq_uniq _ h3
    change f (fun i => add (u i) (v i)) =
      q (f (fun i => ρ.symm (u i))) (f (fun i => lam.symm (v i))) at h3eq
    rw [h3eq, hρ_eq, hlam_eq]
  let Z : Set A := {a |
    (∀ u, add a u = add u a) ∧
    (∀ u v, add (add a u) v = add a (add u v)) ∧
    (∀ u v, add (add u a) v = add u (add a v)) ∧
    (∀ u v, add (add u v) a = add u (add v a))}
  have hZ_zero : zero ∈ Z :=
    ⟨fun u => by rw [hzero_add, hadd_zero],
     fun u v => by rw [hzero_add, hzero_add],
     fun u v => by rw [hadd_zero, hzero_add],
     fun u v => by rw [hadd_zero, hadd_zero]⟩
  have hZ_add : ∀ {a b}, a ∈ Z → b ∈ Z → add a b ∈ Z := by
    intro a b ⟨hcA, hlA, hmA, hrA⟩ ⟨hcB, hlB, hmB, hrB⟩
    refine ⟨fun u => ?_, fun u v => ?_, fun u v => ?_, fun u v => ?_⟩
    · rw [hlA, hcB u, ← hlA, hcA u, hmA]
    · rw [hlA, hlA, hlB, ← hlA]
    · rw [← hmA, hmB, hmA, ← hlA]
    · rw [← hmA, hrA, hrB, hmA]
  have hα_Z : ∀ (i : Fin m) (x : A), t (Function.update (fun _ => zero) i x) ∈ Z := by
    intro i x
    let δ : Fin m → A := Function.update (fun _ => zero) i x
    have hsurj : ∀ u : A, ∃ y : Fin m → A, y i = zero ∧ t y = u := fun u => htrans zero u i
    refine ⟨fun u => ?_, fun u v => ?_, fun u v => ?_, fun u v => ?_⟩
    · obtain ⟨y, hyi, hty⟩ := hsurj u
      rw [← hty, ← hadd_f ht, ← hadd_f ht]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self, hyi, hadd_zero, hzero_add]
      · simp only [Function.update_of_ne hj, hzero_add, hadd_zero]
    · obtain ⟨y₁, hy₁i, hty₁⟩ := hsurj u
      obtain ⟨y₂, hy₂i, hty₂⟩ := hsurj v
      rw [← hty₁, ← hty₂, ← hadd_f ht, ← hadd_f ht, ← hadd_f ht, ← hadd_f ht]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self, hy₁i, hy₂i, hadd_zero]
      · simp only [Function.update_of_ne hj, hzero_add]
    · obtain ⟨y₁, hy₁i, hty₁⟩ := hsurj u
      obtain ⟨y₂, hy₂i, hty₂⟩ := hsurj v
      rw [← hty₁, ← hty₂, ← hadd_f ht, ← hadd_f ht, ← hadd_f ht, ← hadd_f ht]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self, hy₁i, hy₂i, hzero_add, hadd_zero]
      · simp only [Function.update_of_ne hj, hadd_zero, hzero_add]
    · obtain ⟨y₁, hy₁i, hty₁⟩ := hsurj u
      obtain ⟨y₂, hy₂i, hty₂⟩ := hsurj v
      rw [← hty₁, ← hty₂, ← hadd_f ht, ← hadd_f ht, ← hadd_f ht, ← hadd_f ht]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self, hy₁i, hy₂i, hzero_add]
      · simp only [Function.update_of_ne hj, hadd_zero]
  have hall_Z : ∀ x : A, x ∈ Z := by
    intro x
    have hstep : ∀ k ≤ m, t (fun j : Fin m => if j.1 < k then x else zero) ∈ Z := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : (fun j : Fin m => if j.1 < 0 then x else zero) = fun _ => zero := by
          funext j; simp
        rw [h0, (FinAlg.mem_clone_iff.mp ht).idempotent hid zero]
        exact hZ_zero
      | succ k ih =>
        intro hk
        have hdecomp : (fun j : Fin m => if j.1 < k + 1 then x else zero) =
            fun j => add (if j.1 < k then x else zero)
              (Function.update (fun _ => zero) ⟨k, by omega⟩ x j) := by
          funext j
          by_cases h1 : j.1 < k
          · have h2 : j.1 < k + 1 := by omega
            have hne : j ≠ ⟨k, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [h1, h2, Function.update_of_ne hne, hadd_zero]
          · by_cases h2 : j.1 = k
            · have hj : j = ⟨k, by omega⟩ := Fin.ext h2
              have hlt : j.1 < k + 1 := by omega
              simp only [h1, hlt, ↓reduceIte]
              rw [hj, Function.update_self, hzero_add]
            · have hnot : ¬ j.1 < k + 1 := by omega
              have hne : j ≠ ⟨k, by omega⟩ := fun h => h2 (congrArg Fin.val h)
              simp [h1, hnot, Function.update_of_ne hne, hadd_zero]
        rw [hdecomp, hadd_f ht]
        exact hZ_add (ih (by omega)) (hα_Z ⟨k, by omega⟩ x)
    have hm_res := hstep m le_rfl
    have hall : (fun j : Fin m => if j.1 < m then x else zero) = fun _ => x := by
      funext j; simp [j.2]
    rw [hall, (FinAlg.mem_clone_iff.mp ht).idempotent hid x] at hm_res
    exact hm_res
  have hneg_ex : ∀ x : A, ∃ y : A, add y x = zero := by
    intro x
    have hsurj : Function.Surjective (fun y : A => add y x) := by
      have hinj : Function.Injective (fun y : A => add y x) := fun y₁ y₂ heq =>
        ρ.symm.injective (hq_inj1 (lam.symm x) heq)
      exact Finite.injective_iff_surjective.mp hinj
    exact hsurj zero
  choose neg hneg using hneg_ex
  let _ : Zero A := ⟨zero⟩
  let _ : Add A := ⟨add⟩
  let _ : Neg A := ⟨neg⟩
  let grp : AddCommGroup A :=
    { add := add
      zero := zero
      neg := neg
      add_assoc := fun a b c => (hall_Z a).2.1 b c
      zero_add := hzero_add
      add_zero := hadd_zero
      add_comm := fun a b => (hall_Z a).1 b
      neg_add_cancel := hneg
      nsmul := nsmulRec
      zsmul := zsmulRec }
  exact ⟨grp, fun hf u v => hadd_f hf u v⟩

private def prodFin {R : Type*} [Monoid R] : ∀ (k : ℕ), (Fin k → R) → R
  | 0, _ => 1
  | k + 1, f => prodFin k (f ∘ Fin.castSucc) * f (Fin.last k)

private theorem prodFin_mem_of_mul_closed {R : Type*} [Monoid R] {S : Set R}
    (hmul : ∀ {a b}, a ∈ S → b ∈ S → a * b ∈ S) :
    ∀ {k : ℕ}, 0 < k → ∀ (f : Fin k → R), (∀ i, f i ∈ S) → prodFin k f ∈ S := by
  intro k hk f hf
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      dsimp only [prodFin]
      rw [one_mul]; exact hf 0
    | succ k ih =>
      dsimp only [prodFin]
      exact hmul (ih (Nat.succ_pos k) (f ∘ Fin.castSucc) (fun i => hf _)) (hf _)

private theorem prodFin_congr {R : Type*} [Monoid R] {m n : ℕ} (h : m = n)
    (f : Fin m → R) (g : Fin n → R) (hfg : ∀ i : Fin m, f i = g ⟨i.1, h ▸ i.2⟩) :
    prodFin m f = prodFin n g := by
  subst h; congr 1; funext i; exact hfg i

private theorem prodFin_split {R : Type*} [Monoid R] :
    ∀ {n : ℕ} (f : Fin n → R) (k : ℕ) (hk : k ≤ n),
      prodFin n f =
        prodFin k (fun i => f ⟨i.1, lt_of_lt_of_le i.2 hk⟩) *
        prodFin (n - k) (fun i => f ⟨k + i.1, by omega⟩) := by
  intro n
  induction n with
  | zero =>
    intro f k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [prodFin]
  | succ n ih =>
    intro f k hk
    by_cases hkn : k = n + 1
    · subst hkn
      have h0 : prodFin (n + 1 - (n + 1)) (fun i => f ⟨n + 1 + i.1, by omega⟩) = 1 :=
        (prodFin_congr (by omega) _ (fun i : Fin 0 => Fin.elim0 i)
          (fun i => by exfalso; have := i.2; omega)).trans rfl
      rw [h0, mul_one]
    · have hkle : k ≤ n := by omega
      have hprod_eq : prodFin (n + 1 - k) (fun i => f ⟨k + i.1, by omega⟩) =
          prodFin ((n - k) + 1) (fun i => f ⟨k + i.1, by omega⟩) :=
        prodFin_congr (by omega) _ _ (fun _ => rfl)
      rw [hprod_eq]
      dsimp only [prodFin]
      rw [← mul_assoc]
      have hih := ih (f ∘ Fin.castSucc) k hkle
      rw [hih]
      congr 1
      congr 1; apply Fin.ext; dsimp [Fin.last]; omega

private theorem finite_nil_semigroup_nilpotent {R : Type*} [MonoidWithZero R] [Finite R]
    {S : Set R} (hmul : ∀ {a b}, a ∈ S → b ∈ S → a * b ∈ S)
    (hnil : ∀ a ∈ S, ∃ r : ℕ, 0 < r ∧ a ^ r = 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ (f : Fin d → R), (∀ i, f i ∈ S) → prodFin d f = 0 := by
  classical
  have : Fintype R := Fintype.ofFinite R
  refine ⟨Fintype.card R + 1, Nat.succ_pos _, fun f hf => ?_⟩
  let pref : Fin (Fintype.card R + 1) → R := fun k =>
    prodFin (k.1 + 1) (fun j => f ⟨j.1, by omega⟩)
  have hnotinj : ¬ Function.Injective pref := by
    intro hinj
    have hle := Fintype.card_le_of_injective pref hinj
    rw [Fintype.card_fin] at hle; omega
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hex : ∃ a b : Fin (Fintype.card R + 1), a.1 < b.1 ∧ pref a = pref b := by
    rcases Nat.lt_or_gt.mp (fun h => hij_ne (Fin.ext h)) with h | h
    · exact ⟨i, j, h, hij_eq⟩
    · exact ⟨j, i, h, hij_eq.symm⟩
  obtain ⟨a, b, hab, hpeq⟩ := hex
  let pA : R := pref a
  let u : R := prodFin (b.1 - a.1) (fun r => f ⟨a.1 + 1 + r.1, by omega⟩)
  have huS : u ∈ S := prodFin_mem_of_mul_closed hmul (by omega) _ (fun r => hf _)
  have hp_mul : pA * u = pA := by
    have hsplit := prodFin_split (fun r : Fin (b.1 + 1) => f ⟨r.1, by omega⟩) (a.1 + 1) (by omega)
    have hsplit' : pref b = pA * u := by
      change prodFin (b.1 + 1) (fun r => f ⟨r.1, by omega⟩) = pA * u
      rw [hsplit]
      congr 1
      exact prodFin_congr (by omega) _ _ (fun _ => rfl)
    exact hsplit'.symm.trans hpeq.symm
  have hp_pow : ∀ r : ℕ, pA * u ^ r = pA := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, ← mul_assoc, ih, hp_mul]
  obtain ⟨r, _, hur⟩ := hnil u huS
  have hp0 : pA = 0 := by rw [← hp_pow r, hur, mul_zero]
  rw [prodFin_split f (a.1 + 1) (by omega)]
  change pA * _ = 0
  rw [hp0, zero_mul]

/-- Every simple finite idempotent abelian Taylor algebra with a strongly functional ternary
subpower is an affine module. -/
theorem isAffineModule_of_simple_abelian_sf {σ : AlgSignature.{u}} {A : Type v}
    [Finite A] {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor)
    (hsimp : 𝒜.IsSimple) (hab : 𝒜.IsAbelian)
    {T₀ : Set (Fin 3 → A)} (hT₀sub : 𝒜.IsSubpower T₀)
    (hT₀sf : FinAlg.IsStronglyFunctional T₀) :
    𝒜.IsAffineModule := by
  classical
  have : Nontrivial A := hsimp.1
  have : Nonempty A := inferInstance
  have : Fintype A := Fintype.ofFinite A
  have htrans_ex : ∃ (m : ℕ) (_ : 0 < m) (t : (Fin m → A) → A),
      t ∈ 𝒜.clone.ops m ∧ IsTransitiveOp t := by
    rcases prop_transitive_or_projective hid with h | ⟨B, hBnt, hBproj⟩
    · exact h
    · exact (not_absorbs2_of_isAbelian hid hab (prop_projective_implies_binabs hT hBproj) hBnt).elim
  obtain ⟨m, _, t, ht, htrans⟩ := htrans_ex
  obtain ⟨grp, hadd_f⟩ := exists_addCommGroup_of_sf_transitive hid hT₀sub hT₀sf ht htrans
  let _ : AddCommGroup A := grp
  have hsum_f : ∀ {n : ℕ} {f : (Fin n → A) → A}, f ∈ 𝒜.clone.ops n →
      ∀ a : Fin n → A, f a = ∑ i : Fin n, f (Function.update (fun _ => (0 : A)) i (a i)) := by
    intro n f hf a
    have hfe0 : f (fun _ => (0 : A)) = 0 := (FinAlg.mem_clone_iff.mp hf).idempotent hid 0
    have hsub : ∀ s : Finset (Fin n),
        f (fun j => if j ∈ s then a j else 0) =
          ∑ i ∈ s, f (Function.update (fun _ => (0 : A)) i (a i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hfe0]
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, ← ih]
        have hdecomp : (fun j : Fin n => if j ∈ insert k s then a j else 0) =
            fun j => Function.update (fun _ => (0 : A)) k (a k) j +
              (if j ∈ s then a j else 0) := by
          funext j
          by_cases hjk : j = k
          · subst hjk; simp [hk]
          · simp [hjk]
        rw [hdecomp, hadd_f hf]
    simpa using hsub Finset.univ
  have : Finite (AddMonoid.End A) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Fintype (AddMonoid.End A) := Fintype.ofFinite (AddMonoid.End A)
  have hsum_end_apply : ∀ {m' : ℕ} (s : Finset (Fin m')) (g : Fin m' → AddMonoid.End A) (x : A),
      (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
    intro m' s g x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change g a x + (∑ i ∈ s, g i) x = g a x + ∑ i ∈ s, g i x
      rw [ih]
  let mkEnd : ∀ {n : ℕ} {f : (Fin n → A) → A}, f ∈ 𝒜.clone.ops n → Fin n → AddMonoid.End A :=
    fun {n} {f} hf i =>
      { toFun := fun x => f (Function.update (fun _ => (0 : A)) i x)
        map_zero' := by
          have h0 : Function.update (fun _ : Fin n => (0 : A)) i 0 = fun _ => 0 := by
            funext j; by_cases h : j = i <;> simp [h]
          rw [h0]; exact (FinAlg.mem_clone_iff.mp hf).idempotent hid 0
        map_add' := fun x y => by
          have hxy : Function.update (fun _ : Fin n => (0 : A)) i (x + y) =
              fun j => Function.update (fun _ => 0) i x j +
                Function.update (fun _ => 0) i y j := by
            funext j
            by_cases h : j = i
            · subst h; simp
            · simp [Function.update_of_ne h]
          rw [hxy, hadd_f hf] }
  have hmkEnd_sum : ∀ {n : ℕ} {f : (Fin n → A) → A} (hf : f ∈ 𝒜.clone.ops n),
      (∑ i : Fin n, mkEnd hf i) = 1 := by
    intro n f hf
    ext x
    rw [hsum_end_apply, AddMonoid.End.one_apply]
    change (∑ i : Fin n, f (Function.update (fun _ => 0) i x)) = x
    rw [← hsum_f hf (fun _ => x)]
    exact (FinAlg.mem_clone_iff.mp hf).idempotent hid x
  let C2 : Set (AddMonoid.End A) :=
    {a | (fun p : Fin 2 → A => a (p 0) + ((1 : AddMonoid.End A) - a) (p 1)) ∈ 𝒜.clone.ops 2}
  have hC2_one : (1 : AddMonoid.End A) ∈ C2 := by
    change (fun p : Fin 2 → A => (1 : AddMonoid.End A) (p 0) +
      ((1 : AddMonoid.End A) - 1) (p 1)) ∈ 𝒜.clone.ops 2
    convert 𝒜.clone.proj (n := 2) 0 using 1
    funext p
    rw [sub_self]
    change p 0 + 0 = p 0; exact add_zero _
  have hC2_mul : ∀ {a b}, a ∈ C2 → b ∈ C2 → a * b ∈ C2 := by
    intro a b ha hb
    change (fun p : Fin 2 → A => (a * b) (p 0) + ((1 : AddMonoid.End A) - a * b) (p 1)) ∈
      𝒜.clone.ops 2
    have hcomp := 𝒜.clone.comp (by decide : 0 < 2) (by decide : 0 < 2) ha
      (g := ![fun p : Fin 2 → A => b (p 0) + ((1 : AddMonoid.End A) - b) (p 1), fun p => p 1])
      (fun i => by fin_cases i; exacts [hb, 𝒜.clone.proj 1])
    convert hcomp using 1
    funext p
    change a (b (p 0)) + (p 1 - a (b (p 1))) = a (b (p 0) + (p 1 - b (p 1))) + (p 1 - a (p 1))
    rw [map_add, map_sub]; abel
  have hC2_sub : ∀ {a}, a ∈ C2 → (1 : AddMonoid.End A) - a ∈ C2 := by
    intro a ha
    change (fun p : Fin 2 → A => ((1 : AddMonoid.End A) - a) (p 0) +
      ((1 : AddMonoid.End A) - (1 - a)) (p 1)) ∈ 𝒜.clone.ops 2
    have hmin := 𝒜.clone.minor (by decide : 0 < 2) (by decide : 0 < 2) ha ![1, 0]
    convert hmin using 1
    funext p
    change (p 0 - a (p 0)) + (p 1 - (p 1 - a (p 1))) = a (p 1) + (p 0 - a (p 0))
    abel
  have hmkEnd_mem_C2 : ∀ {n : ℕ} {f : (Fin n → A) → A} (hf : f ∈ 𝒜.clone.ops n) (i : Fin n),
      mkEnd hf i ∈ C2 := by
    intro n f hf i
    change (fun p : Fin 2 → A => mkEnd hf i (p 0) +
      ((1 : AddMonoid.End A) - mkEnd hf i) (p 1)) ∈ 𝒜.clone.ops 2
    have hn : 0 < n := 𝒜.clone.arity_pos hf
    have hmin := 𝒜.clone.minor hn (by decide : 0 < 2) hf (fun j => if j = i then 0 else 1)
    convert hmin using 1
    funext p
    change mkEnd hf i (p 0) + (p 1 - mkEnd hf i (p 1)) = f (fun j => p (if j = i then 0 else 1))
    have harg : (fun j : Fin n => p (if j = i then 0 else 1)) =
        fun j => if j = i then p 0 else p 1 := by funext j; split_ifs <;> rfl
    rw [harg, hsum_f hf]
    have hterm : ∀ j : Fin n,
        f (Function.update (fun _ => (0 : A)) j (if j = i then p 0 else p 1)) =
          if j = i then mkEnd hf i (p 0) else mkEnd hf j (p 1) := by
      intro j; by_cases h : j = i
      · subst h; simp only [↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]; rfl
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : (∑ j ∈ Finset.univ.erase i,
        if j = i then mkEnd hf i (p 0) else mkEnd hf j (p 1)) =
        ∑ j ∈ Finset.univ.erase i, mkEnd hf j (p 1) :=
      Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]
    have h1 : mkEnd hf i (p 1) + ∑ j ∈ Finset.univ.erase i, mkEnd hf j (p 1) = p 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun j => mkEnd hf j (p 1)) (Finset.mem_univ i)]
      have h2 := congrFun (congrArg DFunLike.coe (hmkEnd_sum hf)) (p 1)
      rwa [hsum_end_apply, AddMonoid.End.one_apply] at h2
    have hsub_eq : ∑ j ∈ Finset.univ.erase i, mkEnd hf j (p 1) = p 1 - mkEnd hf i (p 1) :=
      eq_sub_of_add_eq' h1
    rw [hsub_eq]
  -- Any `C2`-invariant subgroup `H ≤ A` yields a congruence on `𝒜`, hence is `{0}` or `univ`.
  have hsubmod_dichot : ∀ (H : Set A), (0 : A) ∈ H →
      (∀ {x y}, x ∈ H → y ∈ H → x + y ∈ H) → (∀ {x}, x ∈ H → -x ∈ H) →
      (∀ a ∈ C2, ∀ x ∈ H, a x ∈ H) → (∀ x ∈ H, x = 0) ∨ H = Set.univ := by
    intro H h0 haddH hnegH hC2H
    let θ : 𝒜.Congruence :=
      { rel := fun x y => x - y ∈ H
        iseqv :=
          ⟨fun x => by simpa [sub_self] using h0,
           fun {x y} h => by
             have : y - x = -(x - y) := by abel
             rw [this]; exact hnegH h,
           fun {x y z} h1 h2 => by
             have : x - z = (x - y) + (y - z) := by abel
             rw [this]; exact haddH h1 h2⟩
        compat := fun sym x y hxy => by
          have hf : 𝒜.interp sym ∈ 𝒜.clone.ops (σ.arity sym) := 𝒜.interp_mem_clone sym
          have hsub_eq : 𝒜.interp sym x - 𝒜.interp sym y =
              𝒜.interp sym (fun i => x i - y i) := by
            have hadd := hadd_f hf (fun i => x i - y i) y
            have hxy' : (fun i => x i - y i + y i) = x := funext fun i => sub_add_cancel _ _
            rw [hxy'] at hadd
            rw [hadd]; abel
          rw [hsub_eq, hsum_f hf]
          have hsumH : ∀ s : Finset (Fin (σ.arity sym)),
              (∑ i ∈ s, mkEnd hf i (x i - y i)) ∈ H := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using h0
            | insert k s hk ih =>
              rw [Finset.sum_insert hk]
              exact haddH (hC2H _ (hmkEnd_mem_C2 hf k) _ (hxy k)) ih
          exact hsumH Finset.univ }
    rcases hsimp.2 θ with hbot | htop
    · left
      intro x hx
      have hrel : θ.rel x 0 := by simpa [θ] using hx
      rw [hbot] at hrel; exact hrel
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      have hrel : θ.rel x 0 := by rw [htop]; trivial
      simpa [θ] using hrel
  -- Step 1: Prime exponent `p₀` of `(A, +)`!
  obtain ⟨p₀, hp₀_prime, hp₀_zero⟩ : ∃ p₀ : ℕ, p₀.Prime ∧ ∀ a : A, p₀ • a = 0 := by
    obtain ⟨a₀, ha₀⟩ : ∃ a : A, a ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := hsimp.1.exists_pair_ne
      by_cases hx : x = 0
      · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
      · exact ⟨x, hx⟩
    have hfin : IsOfFinAddOrder a₀ := isOfFinAddOrder_of_finite a₀
    have hord_pos : 0 < addOrderOf a₀ := addOrderOf_pos_iff.mpr hfin
    have hord_ne1 : addOrderOf a₀ ≠ 1 := fun h => ha₀ (by
      have h0 := addOrderOf_nsmul_eq_zero (x := a₀)
      rwa [h, one_nsmul] at h0)
    obtain ⟨p₀, hp₀, hdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
    let H : Set A := {x | p₀ • x = 0}
    have hH_dichot := hsubmod_dichot H (smul_zero p₀)
      (fun {x y} hx hy => by change p₀ • (x + y) = 0; rw [smul_add, hx, hy, add_zero])
      (fun {x} hx => by change p₀ • (-x) = 0; rw [smul_neg, hx, neg_zero])
      (fun a _ x hx => by change p₀ • a x = 0; rw [← map_nsmul, hx, map_zero])
    rcases hH_dichot with htriv | huniv
    · exfalso
      let q := addOrderOf a₀ / p₀
      have hqp : q * p₀ = addOrderOf a₀ := Nat.div_mul_cancel hdvd
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with hq0 | hqpos
        · rw [hq0, zero_mul] at hqp; omega
        · exact hqpos
      have hq_lt : q < addOrderOf a₀ := by
        have h2 : 2 ≤ p₀ := hp₀.two_le
        nlinarith
      have hqa_mem : q • a₀ ∈ H := by
        change p₀ • (q • a₀) = 0
        have hmul : p₀ • (q • a₀) = (q * p₀) • a₀ := (mul_nsmul a₀ q p₀).symm
        rw [hmul, hqp, addOrderOf_nsmul_eq_zero]
      have hqa0 : q • a₀ = 0 := htriv _ hqa_mem
      have hdvd' := addOrderOf_dvd_of_nsmul_eq_zero hqa0
      have hle := Nat.le_of_dvd hq_pos hdvd'
      omega
    · refine ⟨p₀, hp₀, fun a => ?_⟩
      have ha : a ∈ H := huniv ▸ Set.mem_univ a
      exact ha
  -- Step 2: From 6-ary Siggers, build `J = {r | r(u+w)+(1-2r)v ∈ Clo₃(𝒜)}`
  -- with `r₁ + r₂ + r₃ = 1`.
  obtain ⟨s, hs_mem, hs_sig⟩ := exists_siggers6_of_isTaylor hid hT
  let c : Fin 6 → AddMonoid.End A := mkEnd hs_mem
  have hc_sum : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 = 1 := by
    have h := hmkEnd_sum hs_mem
    rw [Fin.sum_univ_six] at h
    exact h
  have hs_eval : ∀ x : Fin 6 → A,
      s x = c 0 (x 0) + c 1 (x 1) + c 2 (x 2) + c 3 (x 3) + c 4 (x 4) + c 5 (x 5) := by
    intro x
    rw [hsum_f hs_mem x, Fin.sum_univ_six]; rfl
  have hsig_x : c 0 + c 2 = c 1 + c 3 := by
    ext x
    change c 0 x + c 2 x = c 1 x + c 3 x
    have h := hs_sig x 0 0
    rw [hs_eval, hs_eval] at h
    simpa [map_zero] using h
  have hsig_y : c 1 + c 4 = c 0 + c 5 := by
    ext y
    change c 1 y + c 4 y = c 0 y + c 5 y
    have h := hs_sig 0 y 0
    rw [hs_eval, hs_eval] at h
    simpa [map_zero] using h
  have hsig_z : c 3 + c 5 = c 2 + c 4 := by
    ext z
    change c 3 z + c 5 z = c 2 z + c 4 z
    have h := hs_sig 0 0 z
    rw [hs_eval, hs_eval] at h
    simpa [map_zero] using h
  let pOp : AddMonoid.End A → (Fin 3 → A) → A := fun r q =>
    r (q 0 + q 2) + ((1 : AddMonoid.End A) - (2 : ℕ) • r) (q 1)
  let J : Set (AddMonoid.End A) := {r | pOp r ∈ 𝒜.clone.ops 3}
  have hJ_zero : (0 : AddMonoid.End A) ∈ J := by
    change pOp 0 ∈ 𝒜.clone.ops 3
    convert 𝒜.clone.proj (n := 3) 1 using 1
    funext q; dsimp only [pOp]; rw [smul_zero, sub_zero]
    change (0 : A) + q 1 = q 1; exact zero_add _
  have hJ_r1 : c 0 + c 2 ∈ J := by
    change pOp (c 0 + c 2) ∈ 𝒜.clone.ops 3
    have hmin := 𝒜.clone.minor (by decide : 0 < 6) (by decide : 0 < 3) hs_mem ![0, 2, 0, 2, 1, 1]
    convert hmin using 1
    funext q
    change (c 0 + c 2) (q 0 + q 2) + (1 - (2 : ℕ) • (c 0 + c 2)) (q 1) =
      s (q ∘ ![0, 2, 0, 2, 1, 1])
    rw [hs_eval]
    have h45 : c 4 + c 5 = 1 - (2 : ℕ) • (c 0 + c 2) := by
      have h1 : (c 0 + c 2) + (c 1 + c 3) + (c 4 + c 5) = 1 := by rw [← hc_sum]; abel
      rw [← hsig_x] at h1
      rw [two_nsmul, ← h1]; abel
    rw [← h45]
    change (c 0 (q 0 + q 2) + c 2 (q 0 + q 2)) + (c 4 (q 1) + c 5 (q 1)) = _
    simp only [map_add]
    have hx := congrFun (congrArg DFunLike.coe hsig_x) (q 2)
    change c 0 (q 2) + c 2 (q 2) = c 1 (q 2) + c 3 (q 2) at hx
    dsimp [Function.comp]
    calc c 0 (q 0) + c 0 (q 2) + (c 2 (q 0) + c 2 (q 2)) + (c 4 (q 1) + c 5 (q 1))
        = c 0 (q 0) + (c 0 (q 2) + c 2 (q 2)) + c 2 (q 0) + c 4 (q 1) + c 5 (q 1) := by abel
      _ = c 0 (q 0) + (c 1 (q 2) + c 3 (q 2)) + c 2 (q 0) + c 4 (q 1) + c 5 (q 1) := by rw [hx]
      _ = _ := by abel
  have hJ_r2 : c 1 + c 4 ∈ J := by
    change pOp (c 1 + c 4) ∈ 𝒜.clone.ops 3
    have hmin := 𝒜.clone.minor (by decide : 0 < 6) (by decide : 0 < 3) hs_mem ![2, 0, 1, 1, 0, 2]
    convert hmin using 1
    funext q
    change (c 1 + c 4) (q 0 + q 2) + (1 - (2 : ℕ) • (c 1 + c 4)) (q 1) =
      s (q ∘ ![2, 0, 1, 1, 0, 2])
    rw [hs_eval]
    have h23 : c 2 + c 3 = 1 - (2 : ℕ) • (c 1 + c 4) := by
      have h1 : (c 1 + c 4) + (c 0 + c 5) + (c 2 + c 3) = 1 := by rw [← hc_sum]; abel
      rw [← hsig_y] at h1
      rw [two_nsmul, ← h1]; abel
    rw [← h23]
    change (c 1 (q 0 + q 2) + c 4 (q 0 + q 2)) + (c 2 (q 1) + c 3 (q 1)) = _
    simp only [map_add]
    have hy := congrFun (congrArg DFunLike.coe hsig_y) (q 2)
    change c 1 (q 2) + c 4 (q 2) = c 0 (q 2) + c 5 (q 2) at hy
    dsimp [Function.comp]
    calc c 1 (q 0) + c 1 (q 2) + (c 4 (q 0) + c 4 (q 2)) + (c 2 (q 1) + c 3 (q 1))
        = (c 1 (q 2) + c 4 (q 2)) + c 1 (q 0) + c 2 (q 1) + c 3 (q 1) + c 4 (q 0) := by abel
      _ = (c 0 (q 2) + c 5 (q 2)) + c 1 (q 0) + c 2 (q 1) + c 3 (q 1) + c 4 (q 0) := by rw [hy]
      _ = _ := by abel
  have hJ_r3 : c 3 + c 5 ∈ J := by
    change pOp (c 3 + c 5) ∈ 𝒜.clone.ops 3
    have hmin := 𝒜.clone.minor (by decide : 0 < 6) (by decide : 0 < 3) hs_mem ![1, 1, 2, 0, 2, 0]
    convert hmin using 1
    funext q
    change (c 3 + c 5) (q 0 + q 2) + (1 - (2 : ℕ) • (c 3 + c 5)) (q 1) =
      s (q ∘ ![1, 1, 2, 0, 2, 0])
    rw [hs_eval]
    have h01 : c 0 + c 1 = 1 - (2 : ℕ) • (c 3 + c 5) := by
      have h1 : (c 3 + c 5) + (c 2 + c 4) + (c 0 + c 1) = 1 := by rw [← hc_sum]; abel
      rw [← hsig_z] at h1
      rw [two_nsmul, ← h1]; abel
    rw [← h01]
    change (c 3 (q 0 + q 2) + c 5 (q 0 + q 2)) + (c 0 (q 1) + c 1 (q 1)) = _
    simp only [map_add]
    have hz := congrFun (congrArg DFunLike.coe hsig_z) (q 2)
    change c 3 (q 2) + c 5 (q 2) = c 2 (q 2) + c 4 (q 2) at hz
    dsimp [Function.comp]
    calc c 3 (q 0) + c 3 (q 2) + (c 5 (q 0) + c 5 (q 2)) + (c 0 (q 1) + c 1 (q 1))
        = c 0 (q 1) + c 1 (q 1) + (c 3 (q 2) + c 5 (q 2)) + c 3 (q 0) + c 5 (q 0) := by abel
      _ = c 0 (q 1) + c 1 (q 1) + (c 2 (q 2) + c 4 (q 2)) + c 3 (q 0) + c 5 (q 0) := by rw [hz]
      _ = _ := by abel
  have hJ_circle : ∀ {r₁ r₂}, r₁ ∈ J → r₂ ∈ J → r₁ + r₂ - (2 : ℕ) • (r₁ * r₂) ∈ J := by
    intro r₁ r₂ hr₁ hr₂
    change pOp (r₁ + r₂ - (2 : ℕ) • (r₁ * r₂)) ∈ 𝒜.clone.ops 3
    have hcomp := 𝒜.clone.comp (by decide : 0 < 3) (by decide : 0 < 3) hr₁
      (g := ![fun q => q 0, pOp r₂, fun q => q 2])
      (fun i => by fin_cases i; exacts [𝒜.clone.proj 0, hr₂, 𝒜.clone.proj 2])
    convert hcomp using 1
    funext q
    change (r₁ (q 0 + q 2) + r₂ (q 0 + q 2) - 2 • r₁ (r₂ (q 0 + q 2))) +
        (q 1 - 2 • (r₁ (q 1) + r₂ (q 1) - 2 • r₁ (r₂ (q 1)))) =
      r₁ (q 0 + q 2) + ((r₂ (q 0 + q 2) + (q 1 - 2 • r₂ (q 1))) -
        2 • r₁ (r₂ (q 0 + q 2) + (q 1 - 2 • r₂ (q 1))))
    simp only [two_nsmul, map_add, map_sub]
    abel
  have hJ_two_C2 : ∀ {r}, r ∈ J → (2 : ℕ) • r ∈ C2 := by
    intro r hr
    change (fun p : Fin 2 → A => ((2 : ℕ) • r) (p 0) +
      ((1 : AddMonoid.End A) - (2 : ℕ) • r) (p 1)) ∈ 𝒜.clone.ops 2
    have hmin := 𝒜.clone.minor (by decide : 0 < 3) (by decide : 0 < 2) hr ![0, 1, 0]
    convert hmin using 1
    funext p
    change 2 • r (p 0) + (p 1 - 2 • r (p 1)) = r (p 0 + p 0) + (p 1 - 2 • r (p 1))
    rw [two_nsmul, map_add]
  have hJ_lmul : ∀ {a r}, a ∈ C2 → r ∈ J → a * r ∈ J := by
    intro a r ha hr
    change pOp (a * r) ∈ 𝒜.clone.ops 3
    have hcomp := 𝒜.clone.comp (by decide : 0 < 2) (by decide : 0 < 3) ha
      (g := ![pOp r, fun q => q 1])
      (fun i => by fin_cases i; exacts [hr, 𝒜.clone.proj 1])
    convert hcomp using 1
    funext q
    change a (r (q 0 + q 2)) + (q 1 - 2 • a (r (q 1))) =
      a (r (q 0 + q 2) + (q 1 - 2 • r (q 1))) + (q 1 - a (q 1))
    simp only [two_nsmul, map_add, map_sub]
    abel
  have hJ_rmul : ∀ {r a}, r ∈ J → a ∈ C2 → r * a ∈ J := by
    intro r a hr ha
    change pOp (r * a) ∈ 𝒜.clone.ops 3
    have ha0 : (fun q : Fin 3 → A => a (q 0) + ((1 : AddMonoid.End A) - a) (q 1)) ∈
        𝒜.clone.ops 3 :=
      𝒜.clone.minor (by decide : 0 < 2) (by decide : 0 < 3) ha ![0, 1]
    have ha2 : (fun q : Fin 3 → A => a (q 2) + ((1 : AddMonoid.End A) - a) (q 1)) ∈
        𝒜.clone.ops 3 :=
      𝒜.clone.minor (by decide : 0 < 2) (by decide : 0 < 3) ha ![2, 1]
    have hcomp := 𝒜.clone.comp (by decide : 0 < 3) (by decide : 0 < 3) hr
      (g := ![fun q => a (q 0) + ((1 : AddMonoid.End A) - a) (q 1), fun q => q 1,
        fun q => a (q 2) + ((1 : AddMonoid.End A) - a) (q 1)])
      (fun i => by fin_cases i; exacts [ha0, 𝒜.clone.proj 1, ha2])
    convert hcomp using 1
    funext q
    change r (a (q 0 + q 2)) + (q 1 - 2 • r (a (q 1))) =
      r ((a (q 0) + (q 1 - a (q 1))) + (a (q 2) + (q 1 - a (q 1)))) + (q 1 - 2 • r (q 1))
    simp only [two_nsmul, map_add, map_sub]
    abel
  -- Step 3: Derive a Mal'cev term operation!
  have hmal_ex : ∃ m : (Fin 3 → A) → A, m ∈ 𝒜.clone.ops 3 ∧ IsMalcevOp m := by
    by_cases hp2 : p₀ = 2
    · subst hp2
      have htwo_zero : ∀ h : AddMonoid.End A, (2 : ℕ) • h = 0 := fun h => by
        ext x; exact hp₀_zero (h x)
      have hJ_add : ∀ {r₁ r₂}, r₁ ∈ J → r₂ ∈ J → r₁ + r₂ ∈ J := fun hr₁ hr₂ => by
        have h := hJ_circle hr₁ hr₂
        rwa [htwo_zero, sub_zero] at h
      have h1J : (1 : AddMonoid.End A) ∈ J := by
        have h := hJ_add (hJ_add hJ_r1 hJ_r2) hJ_r3
        have heq : (c 0 + c 2) + (c 1 + c 4) + (c 3 + c 5) = 1 := by rw [← hc_sum]; abel
        rwa [heq] at h
      refine ⟨pOp 1, h1J, fun x y => ⟨?_, ?_⟩⟩
      · change (1 : AddMonoid.End A) (y + x) + (1 - (2 : ℕ) • (1 : AddMonoid.End A)) x = y
        rw [htwo_zero, sub_zero]
        change (y + x) + x = y
        have hx2 : x + x = 0 := by rw [← two_nsmul]; exact hp₀_zero x
        calc y + x + x = y + (x + x) := add_assoc y x x
          _ = y + 0 := by rw [hx2]
          _ = y := add_zero y
      · change (1 : AddMonoid.End A) (x + y) + (1 - (2 : ℕ) • (1 : AddMonoid.End A)) x = y
        rw [htwo_zero, sub_zero]
        change (x + y) + x = y
        have hx2 : x + x = 0 := by rw [← two_nsmul]; exact hp₀_zero x
        calc x + y + x = (x + x) + y := by abel
          _ = 0 + y := by rw [hx2]
          _ = y := zero_add y
    · have hp_odd : 2 < p₀ := by have := hp₀_prime.two_le; omega
      have htwo_inj : ∀ h : AddMonoid.End A, (2 : ℕ) • h = 0 → h = 0 := by
        intro h hh
        ext x
        have h2x : 2 • h x = 0 := congrFun (congrArg DFunLike.coe hh) x
        have hpx : p₀ • h x = 0 := hp₀_zero (h x)
        obtain ⟨k, hk⟩ := hp₀_prime.odd_of_ne_two hp2
        rw [hk, add_nsmul, one_nsmul, mul_nsmul, h2x, smul_zero, zero_add] at hpx
        exact hpx
      let K : Set (AddMonoid.End A) := {x | ∃ r ∈ J, x = (2 : ℕ) • r}
      have hK_zero : (0 : AddMonoid.End A) ∈ K := ⟨0, hJ_zero, (smul_zero 2).symm⟩
      have hK_C2 : ∀ {x}, x ∈ K → x ∈ C2 := by rintro x ⟨r, hr, rfl⟩; exact hJ_two_C2 hr
      have hK_circle : ∀ {x y}, x ∈ K → y ∈ K → x + y - x * y ∈ K := by
        rintro x y ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        refine ⟨r₁ + r₂ - (2 : ℕ) • (r₁ * r₂), hJ_circle hr₁ hr₂, ?_⟩
        rw [two_nsmul, two_nsmul, two_nsmul, two_nsmul, mul_add, add_mul]
        abel
      have hK_lmul : ∀ {a x}, a ∈ C2 → x ∈ K → a * x ∈ K := by
        rintro a x ha ⟨r, hr, rfl⟩
        exact ⟨a * r, hJ_lmul ha hr, by rw [two_nsmul, two_nsmul, mul_add]⟩
      have hK_rmul : ∀ {x a}, x ∈ K → a ∈ C2 → x * a ∈ K := by
        rintro x a ⟨r, hr, rfl⟩ ha
        exact ⟨r * a, hJ_rmul hr ha, by rw [two_nsmul, two_nsmul, add_mul]⟩
      let M : Set (AddMonoid.End A) := {u | ∃ x ∈ K, u = 1 - x}
      have : Fintype ↑M := Fintype.ofFinite ↑M
      have hM_one : (1 : AddMonoid.End A) ∈ M := ⟨0, hK_zero, (sub_zero 1).symm⟩
      have hM_C2 : ∀ {u}, u ∈ M → u ∈ C2 := by rintro u ⟨x, hx, rfl⟩; exact hC2_sub (hK_C2 hx)
      have hM_mul : ∀ {u v}, u ∈ M → v ∈ M → u * v ∈ M := by
        rintro u v ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨x + y - x * y, hK_circle hx hy, ?_⟩
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        abel
      have hM_pow : ∀ {u}, u ∈ M → ∀ k : ℕ, u ^ k ∈ M := by
        intro u hu k
        induction k with
        | zero => simpa using hM_one
        | succ k ih => rw [pow_succ]; exact hM_mul ih hu
      have hM_fin : (Set.toFinset M).Nonempty := ⟨1, Set.mem_toFinset.mpr hM_one⟩
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        Finset.exists_min_image (Set.toFinset M) (fun u => (Finset.univ.image u).card) hM_fin
      have hu₀M : u₀ ∈ M := Set.mem_toFinset.mp hu₀_mem
      -- Find an idempotent power `e = u₀ ^ N ∈ M` (`N ≥ 1`)
      have he_ex : ∃ e ∈ M, e * e = e ∧
          ∀ u ∈ M, (Finset.univ.image e).card ≤ (Finset.univ.image u).card := by
        have hnotinj : ¬ Function.Injective
            (fun k : Fin (Fintype.card (AddMonoid.End A) + 1) => u₀ ^ (k.1 + 1)) := by
          intro hinj
          have hle := Fintype.card_le_of_injective _ hinj
          rw [Fintype.card_fin] at hle; omega
        unfold Function.Injective at hnotinj
        push Not at hnotinj
        obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
        have hex : ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ u₀ ^ a = u₀ ^ b := by
          rcases Nat.lt_or_gt.mp (fun h => hij_ne (Fin.ext h)) with h | h
          · exact ⟨i.1 + 1, j.1 + 1, by omega, by omega, hij_eq⟩
          · exact ⟨j.1 + 1, i.1 + 1, by omega, by omega, hij_eq.symm⟩
        obtain ⟨a, b, ha1, hab, hab_eq⟩ := hex
        let d := b - a
        have hd_pos : 0 < d := by omega
        have hstep : ∀ m ≥ a, u₀ ^ (m + d) = u₀ ^ m := by
          intro m hm
          rw [show m + d = (m - a) + b by omega, pow_add, ← hab_eq, ← pow_add,
            show m - a + a = m by omega]
        have hmul_step : ∀ r m, a ≤ m → u₀ ^ (m + r * d) = u₀ ^ m := by
          intro r
          induction r with
          | zero => intro m _; simp
          | succ r ih =>
            intro m hm
            rw [show m + (r + 1) * d = (m + r * d) + d by rw [Nat.add_mul, Nat.one_mul]; omega]
            rw [hstep (m + r * d) (by omega), ih m hm]
        let N := a * d
        have hN_ge : a ≤ N := Nat.le_mul_of_pos_right a hd_pos
        let e := u₀ ^ N
        have heM : e ∈ M := hM_pow hu₀M N
        have hee : e * e = e := by
          dsimp only [e]; rw [← pow_add]; exact hmul_step a N hN_ge
        have hsub_img : Finset.univ.image e ⊆ Finset.univ.image u₀ := by
          intro y hy
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
          have hNpos : 0 < N := Nat.mul_pos (by omega) hd_pos
          have hN1 : N = (N - 1) + 1 := by omega
          refine Finset.mem_image.mpr ⟨(u₀ ^ (N - 1)) x, Finset.mem_univ _, ?_⟩
          change u₀ ((u₀ ^ (N - 1)) x) = (u₀ ^ N) x
          rw [hN1, pow_succ']; rfl
        refine ⟨e, heM, hee, fun u hu => le_trans (Finset.card_le_card hsub_img)
          (hu₀_min u (Set.mem_toFinset.mpr hu))⟩
      obtain ⟨e, heM, hee, he_min⟩ := he_ex
      have he_zero : e = 0 := by
        by_contra he_ne
        let KV : Set (AddMonoid.End A) := {y | ∃ x ∈ K, y = e * x * e}
        have hKV_sub_K : ∀ {y}, y ∈ KV → y ∈ K := by
          rintro y ⟨x, hx, rfl⟩
          exact hK_rmul (hK_lmul (hM_C2 heM) hx) (hM_C2 heM)
        have hKV_mul : ∀ {y₁ y₂}, y₁ ∈ KV → y₂ ∈ KV → y₁ * y₂ ∈ KV := by
          rintro y₁ y₂ hy₁ hy₂
          obtain ⟨x₁, hx₁, rfl⟩ := hy₁
          obtain ⟨x₂, hx₂, rfl⟩ := hy₂
          refine ⟨x₁ * e * x₂, hK_rmul (hK_rmul hx₁ (hM_C2 heM)) (hK_C2 hx₂), ?_⟩
          calc e * x₁ * e * (e * x₂ * e) = e * x₁ * (e * e) * x₂ * e := by simp only [mul_assoc]
            _ = e * x₁ * e * x₂ * e := by rw [hee]
            _ = e * (x₁ * e * x₂) * e := by simp only [mul_assoc]
        have hKV_nil : ∀ y ∈ KV, ∃ r : ℕ, 0 < r ∧ y ^ r = 0 := by
          intro y hy
          have hpow_KV : ∀ k ≥ 1, y ^ k ∈ KV := by
            intro k hk
            cases k with
            | zero => omega
            | succ k =>
              induction k with
              | zero => simpa using hy
              | succ k ih => rw [pow_succ]; exact hKV_mul (ih (Nat.succ_pos k)) hy
          have hnotinj : ¬ Function.Injective
              (fun k : Fin (Fintype.card (AddMonoid.End A) + 1) => y ^ (k.1 + 1)) := by
            intro hinj
            have hle := Fintype.card_le_of_injective _ hinj
            rw [Fintype.card_fin] at hle; omega
          unfold Function.Injective at hnotinj
          push Not at hnotinj
          obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
          have hex : ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ y ^ a = y ^ b := by
            rcases Nat.lt_or_gt.mp (fun h => hij_ne (Fin.ext h)) with h | h
            · exact ⟨i.1 + 1, j.1 + 1, by omega, by omega, hij_eq⟩
            · exact ⟨j.1 + 1, i.1 + 1, by omega, by omega, hij_eq.symm⟩
          obtain ⟨a, b, ha1, hab, hab_eq⟩ := hex
          let d := b - a
          have hd_pos : 0 < d := by omega
          have hstep : ∀ m ≥ a, y ^ (m + d) = y ^ m := by
            intro m hm
            rw [show m + d = (m - a) + b by omega, pow_add, ← hab_eq, ← pow_add,
              show m - a + a = m by omega]
          have hmul_step : ∀ r m, a ≤ m → y ^ (m + r * d) = y ^ m := by
            intro r
            induction r with
            | zero => intro m _; simp
            | succ r ih =>
              intro m hm
              rw [show m + (r + 1) * d = (m + r * d) + d by rw [Nat.add_mul, Nat.one_mul]; omega]
              rw [hstep (m + r * d) (by omega), ih m hm]
          let N := a * d
          have hNpos : 0 < N := Nat.mul_pos (by omega) hd_pos
          let f := y ^ N
          have hfKV : f ∈ KV := hpow_KV N hNpos
          have hff : f * f = f := by
            dsimp only [f]; rw [← pow_add]
            exact hmul_step a N (Nat.le_mul_of_pos_right a hd_pos)
          refine ⟨N, hNpos, ?_⟩
          by_contra hf_ne
          have h1fM : (1 : AddMonoid.End A) - f ∈ M := ⟨f, hKV_sub_K hfKV, rfl⟩
          have huM : e * (1 - f) * e ∈ M := hM_mul (hM_mul heM h1fM) heM
          have hfe : e * f = f ∧ f * e = f := by
            obtain ⟨x, _, hfx⟩ := hfKV
            rw [hfx]
            constructor
            · rw [← mul_assoc, ← mul_assoc, hee]
            · rw [mul_assoc, hee]
          have hu_eq : e * (1 - f) * e = e - f := by
            rw [mul_sub, sub_mul, mul_one, hee, hfe.1, hfe.2]
          have hsub_u : Finset.univ.image (e - f) ⊆ Finset.univ.image e := by
            intro z hz
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
            refine Finset.mem_image.mpr ⟨(e - f) x, Finset.mem_univ _, ?_⟩
            have : e * (e - f) = e - f := by rw [mul_sub, hee, hfe.1]
            exact congrFun (congrArg DFunLike.coe this) x
          have hcard_eq : (Finset.univ.image (e - f)).card = (Finset.univ.image e).card :=
            le_antisymm (Finset.card_le_card hsub_u) (hu_eq ▸ he_min _ huM)
          have himg_eq : Finset.univ.image (e - f) = Finset.univ.image e :=
            Finset.eq_of_subset_of_card_le hsub_u (by omega)
          have hsurj_V : Function.Surjective (fun v : Finset.univ.image e =>
              (⟨(e - f) v.1, hsub_u (Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, rfl⟩)⟩ :
                Finset.univ.image e)) := by
            rintro ⟨z, hz⟩
            rw [← himg_eq] at hz
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
            refine ⟨⟨e x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩, Subtype.ext ?_⟩
            have : (e - f) * e = e - f := by rw [sub_mul, hee, hfe.2]
            exact congrFun (congrArg DFunLike.coe this) x
          have hinj_V := Finite.injective_iff_surjective.mpr hsurj_V
          obtain ⟨x₀, hx₀⟩ : ∃ x : A, f x ≠ 0 := by
            by_contra hall; push Not at hall
            exact hf_ne (by ext x; exact hall x)
          have hfx₀_in : f x₀ ∈ Finset.univ.image e := by
            refine Finset.mem_image.mpr ⟨f x₀, Finset.mem_univ _, ?_⟩
            exact congrFun (congrArg DFunLike.coe hfe.1) x₀
          have hzero_in : (0 : A) ∈ Finset.univ.image e :=
            Finset.mem_image.mpr ⟨0, Finset.mem_univ _, map_zero e⟩
          have hkill : (e - f) (f x₀) = (e - f) 0 := by
            rw [map_zero]
            have : (e - f) * f = 0 := by rw [sub_mul, hfe.1, hff, sub_self]
            exact congrFun (congrArg DFunLike.coe this) x₀
          have heq_sub : (⟨f x₀, hfx₀_in⟩ : Finset.univ.image e) = ⟨0, hzero_in⟩ :=
            hinj_V (Subtype.ext hkill)
          exact hx₀ (congrArg Subtype.val heq_sub)
        obtain ⟨d₀, hd₀_pos, hd₀_zero⟩ := finite_nil_semigroup_nilpotent hKV_mul hKV_nil
        have hex_d : ∃ d, 0 < d ∧ ∀ f : Fin d → AddMonoid.End A,
            (∀ i, f i ∈ KV) → prodFin d f = 0 := ⟨d₀, hd₀_pos, hd₀_zero⟩
        let d := @Nat.find _ (Classical.decPred _) hex_d
        have hd_spec := @Nat.find_spec _ (Classical.decPred _) hex_d
        have hw_ex : ∃ w : AddMonoid.End A, w ≠ 0 ∧ e * w = w ∧
            ∀ y ∈ KV, y * w = 0 := by
          by_cases hd1 : d = 1
          · refine ⟨e, he_ne, hee, fun y hy => ?_⟩
            have hy0 : y = 0 := by
              have h : prodFin d (fun _ => y) = 0 := hd_spec.2 (fun _ => y) (fun _ => hy)
              rw [hd1] at h
              simpa [prodFin] using h
            rw [hy0, zero_mul]
          · have hd2 : 2 ≤ d := by have := hd_spec.1; omega
            have hnot_prev := @Nat.find_min _ (Classical.decPred _) hex_d (d - 1) (by omega)
            push Not at hnot_prev
            obtain ⟨f, hfKV, hfne⟩ := hnot_prev (by omega)
            let w := prodFin (d - 1) f
            have hwKV : w ∈ KV := prodFin_mem_of_mul_closed hKV_mul (by omega) f hfKV
            have hew : e * w = w := by
              obtain ⟨x, _, hwx⟩ := hwKV
              rw [hwx, ← mul_assoc, ← mul_assoc, hee]
            refine ⟨w, hfne, hew, fun y hy => ?_⟩
            let f' : Fin d → AddMonoid.End A := fun i =>
              if h0 : i.1 = 0 then y else f ⟨i.1 - 1, by omega⟩
            have hf'KV : ∀ i, f' i ∈ KV := by
              intro i; by_cases h0 : i.1 = 0
              · simp [f', h0, hy]
              · simp [f', h0, hfKV]
            have hsplit := prodFin_split f' 1 (by omega)
            have hprod0 := hd_spec.2 f' hf'KV
            rw [hsplit] at hprod0
            have hleft : prodFin 1 (fun i => f' ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) = y := by
              simp [prodFin, f']
            have hright : prodFin (d - 1) (fun i => f' ⟨1 + i.1, by omega⟩) = w := by
              dsimp only [w]
              congr 1; funext i
              have hne : 1 + i.1 ≠ 0 := by omega
              simp only [f', hne, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega
            rwa [hleft, hright] at hprod0
        obtain ⟨w, hw_ne, hew, hKV_w⟩ := hw_ex
        let H : Set A := {v | ∀ a ∈ C2, ∀ y ∈ KV, y (a v) = 0}
        have hH_dichot := hsubmod_dichot H
          (fun a _ y _ => by simp)
          (fun {x y} hx hy a ha z hz => by
            rw [map_add, map_add, hx a ha z hz, hy a ha z hz, add_zero])
          (fun {x} hx a ha z hz => by rw [map_neg, map_neg, hx a ha z hz, neg_zero])
          (fun b hb x hx a ha z hz => by
            change z ((a * b) x) = 0
            exact hx (a * b) (hC2_mul ha hb) z hz)
        obtain ⟨v₀, hv₀⟩ : ∃ v : A, w v ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (by ext v; exact hall v)
        have hwv₀_H : w v₀ ∈ H := by
          intro a ha y hy
          obtain ⟨k, hkK, rfl⟩ := hy
          have hy' : e * (k * e * a) * e ∈ KV :=
            ⟨k * e * a, hK_rmul (hK_rmul hkK (hM_C2 heM)) ha, rfl⟩
          have hmul0 := hKV_w _ hy'
          have hcalc : (e * k * e) (a (w v₀)) = (e * (k * e * a) * e * w) v₀ := by
            change (e * k * e * a * w) v₀ = (e * (k * e * a) * e * w) v₀
            have : e * (k * e * a) * e * w = e * k * e * a * w := by
              calc e * (k * e * a) * e * w = e * k * e * a * (e * w) := by simp only [mul_assoc]
                _ = e * k * e * a * w := by rw [hew]
            rw [this]
          rw [hcalc, hmul0]; rfl
        rcases hH_dichot with htriv | huniv
        · exact hv₀ (htriv _ hwv₀_H)
        · have hKV_zero : ∀ y ∈ KV, y = 0 := by
            intro y hy
            ext v
            have hv : v ∈ H := huniv ▸ Set.mem_univ v
            simpa using hv 1 hC2_one y hy
          have he1 : e * ((2 : ℕ) • (c 0 + c 2)) * e = 0 :=
            hKV_zero _ ⟨(2 : ℕ) • (c 0 + c 2), ⟨c 0 + c 2, hJ_r1, rfl⟩, rfl⟩
          have he2 : e * ((2 : ℕ) • (c 1 + c 4)) * e = 0 :=
            hKV_zero _ ⟨(2 : ℕ) • (c 1 + c 4), ⟨c 1 + c 4, hJ_r2, rfl⟩, rfl⟩
          have he3 : e * ((2 : ℕ) • (c 3 + c 5)) * e = 0 :=
            hKV_zero _ ⟨(2 : ℕ) • (c 3 + c 5), ⟨c 3 + c 5, hJ_r3, rfl⟩, rfl⟩
          have h2e : (2 : ℕ) • e = 0 := by
            have hsum : (c 0 + c 2) + (c 1 + c 4) + (c 3 + c 5) = 1 := by rw [← hc_sum]; abel
            have hcalc : (2 : ℕ) • e =
                e * ((2 : ℕ) • (c 0 + c 2)) * e +
                e * ((2 : ℕ) • (c 1 + c 4)) * e +
                e * ((2 : ℕ) • (c 3 + c 5)) * e := by
              have h1 : e * ((2 : ℕ) • ((c 0 + c 2) + (c 1 + c 4) + (c 3 + c 5))) * e =
                  e * ((2 : ℕ) • (c 0 + c 2)) * e +
                  e * ((2 : ℕ) • (c 1 + c 4)) * e +
                  e * ((2 : ℕ) • (c 3 + c 5)) * e := by
                simp only [two_nsmul, mul_add, add_mul]; abel
              rw [hsum] at h1
              rw [← h1]
              simp only [two_nsmul, mul_add, add_mul, mul_one, hee]
            rw [hcalc, he1, he2, he3, add_zero, add_zero]
          exact he_ne (htwo_inj e h2e)
      -- Now `e = 0 ∈ M`, so `1 ∈ K`, giving `b(x, y) = 2⁻¹(x + y) ∈ Clo₂(𝒜)`!
      obtain ⟨x₁, hx₁K, hx₁eq⟩ := heM
      have h1K : (1 : AddMonoid.End A) ∈ K := by
        have : x₁ = 1 := by
          have h : (1 : AddMonoid.End A) - x₁ = 0 := hx₁eq.symm.trans he_zero
          exact (sub_eq_zero.mp h).symm
        rwa [← this]
      obtain ⟨r₀, hr₀J, hr₀eq⟩ := h1K
      have hb_mem : (fun p : Fin 2 → A => r₀ (p 0 + p 1)) ∈ 𝒜.clone.ops 2 := by
        have hmin := 𝒜.clone.minor (by decide : 0 < 3) (by decide : 0 < 2) hr₀J ![0, 0, 1]
        convert hmin using 1
        funext p
        change r₀ (p 0 + p 1) = r₀ (p 0 + p 1) + ((1 : AddMonoid.End A) - (2 : ℕ) • r₀) (p 0)
        rw [hr₀eq, sub_self]
        change r₀ (p 0 + p 1) = r₀ (p 0 + p 1) + 0
        exact (add_zero _).symm
      -- Build balanced `2 ^ k`-ary tree of `b(x, y) = r₀(x + y)`
      let tree : ∀ k : ℕ, (Fin (2 ^ k) → A) → A := fun k =>
        Nat.rec (fun x => x 0)
          (fun k g x => r₀ (g (fun i => x ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩) +
            g (fun i => x ⟨2 ^ k + i.1, by have := i.2; rw [pow_succ]; omega⟩))) k
      have htree_mem : ∀ k : ℕ, tree k ∈ 𝒜.clone.ops (2 ^ k) := by
        intro k
        induction k with
        | zero => exact 𝒜.clone.proj 0
        | succ k ih =>
          have h1 : (fun x : Fin (2 ^ (k + 1)) → A =>
              tree k (fun i => x ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩)) ∈
              𝒜.clone.ops (2 ^ (k + 1)) :=
            𝒜.clone.minor (Nat.two_pow_pos k) (Nat.two_pow_pos (k + 1)) ih
              (fun i => ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩)
          have h2 : (fun x : Fin (2 ^ (k + 1)) → A =>
              tree k (fun i => x ⟨2 ^ k + i.1, by have := i.2; rw [pow_succ]; omega⟩)) ∈
              𝒜.clone.ops (2 ^ (k + 1)) :=
            𝒜.clone.minor (Nat.two_pow_pos k) (Nat.two_pow_pos (k + 1)) ih
              (fun i => ⟨2 ^ k + i.1, by have := i.2; rw [pow_succ]; omega⟩)
          have hcomp := 𝒜.clone.comp (by decide : 0 < 2) (Nat.two_pow_pos (k + 1)) hb_mem
            (g := ![fun x => tree k (fun i => x ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩),
              fun x => tree k (fun i => x ⟨2 ^ k + i.1, by have := i.2; rw [pow_succ]; omega⟩)])
            (fun i => by fin_cases i; exacts [h1, h2])
          exact hcomp
      have htree_eval : ∀ (k : ℕ) (x : Fin (2 ^ k) → A),
          (2 ^ k) • tree k x = ∑ i : Fin (2 ^ k), x i := by
        intro k
        induction k with
        | zero => intro x; simp [tree]
        | succ k ih =>
          intro x
          have h2r : ∀ a : A, 2 • r₀ a = a := fun a =>
            congrFun (congrArg DFunLike.coe hr₀eq.symm) a
          let lhs : A := tree k (fun i => x ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩) +
            tree k (fun i => x ⟨2 ^ k + i.1, by have := i.2; rw [pow_succ]; omega⟩)
          have hstep : (2 ^ (k + 1)) • r₀ lhs = (2 ^ k) • lhs := by
            rw [pow_succ', mul_nsmul, h2r]
          change (2 ^ (k + 1)) • r₀ lhs = _
          rw [hstep, smul_add, ih, ih]
          let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
            (finSumFinEquiv).trans (finCongr (by rw [pow_succ]; omega))
          rw [← Equiv.sum_comp e x, Fintype.sum_sum_type]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => rfl)
            (Finset.sum_congr rfl fun i _ => rfl)
      -- Find `d ≥ 1` with `2 ^ d ≡ 1 [MOD p₀]` via Pigeonhole on `Fin (p₀ + 1) → Fin p₀`
      have hpow2_mod : ∃ d : ℕ, 0 < d ∧ 2 ^ d % p₀ = 1 := by
        have hp0 : 0 < p₀ := hp₀_prime.pos
        have hnotinj : ¬ Function.Injective
            (fun k : Fin (p₀ + 1) => (⟨2 ^ k.1 % p₀, Nat.mod_lt _ hp0⟩ : Fin p₀)) := by
          intro hinj
          have hle := Fintype.card_le_of_injective _ hinj
          rw [Fintype.card_fin, Fintype.card_fin] at hle; omega
        unfold Function.Injective at hnotinj
        push Not at hnotinj
        obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
        have hex : ∃ a b : ℕ, a < b ∧ 2 ^ a % p₀ = 2 ^ b % p₀ := by
          rcases Nat.lt_or_gt.mp (fun h => hij_ne (Fin.ext h)) with h | h
          · exact ⟨i.1, j.1, h, congrArg Fin.val hij_eq⟩
          · exact ⟨j.1, i.1, h, (congrArg Fin.val hij_eq).symm⟩
        obtain ⟨a, b, hab, hmod⟩ := hex
        refine ⟨b - a, by omega, ?_⟩
        have hcop : Nat.Coprime (2 ^ a) p₀ :=
          Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp₀_prime).mpr
            (fun hd => by have hle := Nat.le_of_dvd (by decide) hd; omega)).symm
        have hdvd : p₀ ∣ 2 ^ a * (2 ^ (b - a) - 1) := by
          have h1 : 2 ^ a * (2 ^ (b - a) - 1) = 2 ^ b - 2 ^ a := by
            rw [Nat.mul_sub, mul_one, ← pow_add, show a + (b - a) = b by omega]
          rw [h1]
          have hle : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          exact (Nat.modEq_iff_dvd' hle).mp hmod
        have hdvd2 : p₀ ∣ 2 ^ (b - a) - 1 := hcop.symm.dvd_of_dvd_mul_left hdvd
        obtain ⟨q, hq⟩ := hdvd2
        have hpos : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow _ 2 (by decide)
        have hval : 2 ^ (b - a) = p₀ * q + 1 := by omega
        rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p₀)]
      obtain ⟨d, hd_pos, hd_mod⟩ := hpow2_mod
      let M0 : ℕ := d * p₀
      have hM0_ge : p₀ ≤ M0 := Nat.le_mul_of_pos_left p₀ hd_pos
      have h2M0_mod : 2 ^ M0 % p₀ = 1 := by
        dsimp only [M0]
        rw [pow_mul, Nat.pow_mod, hd_mod, one_pow, Nat.mod_eq_of_lt (by omega : 1 < p₀)]
      have h2M0_gt : p₀ < 2 ^ M0 := lt_of_le_of_lt hM0_ge (Nat.lt_two_pow_self)
      have h2M0_smul : ∀ v : A, (2 ^ M0) • v = v := by
        intro v
        have hdiv : 2 ^ M0 = (2 ^ M0 / p₀) * p₀ + 1 := by
          have h := Nat.div_add_mod (2 ^ M0) p₀
          rw [h2M0_mod, Nat.mul_comm] at h; exact h.symm
        rw [hdiv, add_nsmul, one_nsmul, mul_nsmul, hp₀_zero, zero_add]
      let idx : Fin (2 ^ M0) → Fin 3 := fun i =>
        if i.1 = 0 then 0 else if i.1 < p₀ then 1 else 2
      let mOp : (Fin 3 → A) → A := fun q => tree M0 (q ∘ idx)
      have hmOp_mem : mOp ∈ 𝒜.clone.ops 3 :=
        𝒜.clone.minor (Nat.two_pow_pos M0) (by decide : 0 < 3) (htree_mem M0) idx
      have hmOp_eval : ∀ x y z : A, mOp ![x, y, z] = x - y + z := by
        intro x y z
        rw [← h2M0_smul (mOp ![x, y, z]), htree_eval]
        have hsum_split : (∑ i : Fin (2 ^ M0), (![x, y, z] ∘ idx) i) =
            x + (p₀ - 1) • y + (2 ^ M0 - p₀) • z := by
          let S0 : Finset (Fin (2 ^ M0)) := Finset.univ.filter fun i => i.1 = 0
          let S1 : Finset (Fin (2 ^ M0)) := Finset.univ.filter fun i => 0 < i.1 ∧ i.1 < p₀
          let S2 : Finset (Fin (2 ^ M0)) := Finset.univ.filter fun i => p₀ ≤ i.1
          have hdisj01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
          have hdisj012 : Disjoint (S0 ∪ S1) S2 :=
            Finset.disjoint_left.mpr fun i hi hi2 => by
              have h2 := (Finset.mem_filter.mp hi2).2
              rcases Finset.mem_union.mp hi with h | h
              · have := (Finset.mem_filter.mp h).2; omega
              · have := (Finset.mem_filter.mp h).2; omega
          have hunion : S0 ∪ S1 ∪ S2 = Finset.univ := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
              S0, S1, S2]
            omega
          rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
          have hS0eq : S0 = {⟨0, Nat.two_pow_pos M0⟩} := by
            ext i
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
          have hS0 : (∑ i ∈ S0, (![x, y, z] ∘ idx) i) = x := by
            rw [hS0eq, Finset.sum_singleton]; simp [idx]
          have hS1c : S1.card = p₀ - 1 := by
            let f : Fin (p₀ - 1) ↪ Fin (2 ^ M0) :=
              ⟨fun k => ⟨k.1 + 1, by have := k.2; omega⟩, fun a b h => Fin.ext (by
                have := congrArg Fin.val h; dsimp at this; omega)⟩
            have himg : Finset.univ.map f = S1 := by
              ext i
              simp only [Finset.mem_map, Finset.mem_univ, true_and, S1, Finset.mem_filter, f]
              constructor
              · rintro ⟨k, hk⟩
                have hk2 := k.2
                have hv : k.1 + 1 = i.1 := congrArg Fin.val hk
                omega
              · rintro ⟨h1, h2⟩
                refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
                change (i.1 - 1) + 1 = i.1
                omega
            rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          have hS1 : (∑ i ∈ S1, (![x, y, z] ∘ idx) i) = (p₀ - 1) • y := by
            have hconst : ∀ i ∈ S1, (![x, y, z] ∘ idx) i = y := by
              intro i hi
              obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
              have hne : i.1 ≠ 0 := by omega
              change (![x, y, z] : Fin 3 → A) (if i.1 = 0 then 0 else if i.1 < p₀ then 1 else 2) = y
              simp only [hne, h2, ↓reduceIte]; rfl
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, hS1c]
          have hS2 : (∑ i ∈ S2, (![x, y, z] ∘ idx) i) = (2 ^ M0 - p₀) • z := by
            have hconst : ∀ i ∈ S2, (![x, y, z] ∘ idx) i = z := by
              intro i hi
              have h2 := (Finset.mem_filter.mp hi).2
              have hne : i.1 ≠ 0 := by omega
              have hnotlt : ¬ i.1 < p₀ := by omega
              change (![x, y, z] : Fin 3 → A) (if i.1 = 0 then 0 else if i.1 < p₀ then 1 else 2) = z
              simp only [hne, hnotlt, ↓reduceIte]; rfl
            rw [Finset.sum_congr rfl hconst, Finset.sum_const]
            congr 1
            have hcard01 : (S0 ∪ S1).card = p₀ := by
              rw [Finset.card_union_of_disjoint hdisj01, hS0eq, Finset.card_singleton, hS1c]
              omega
            have htot := Finset.card_union_of_disjoint hdisj012
            rw [hunion, Finset.card_univ, Fintype.card_fin, hcard01] at htot
            omega
          rw [hS0, hS1, hS2]
        rw [hsum_split]
        have hy_eq : (p₀ - 1) • y = -y := by
          have h1 : (p₀ - 1) • y + y = 0 := by
            rw [← succ_nsmul, show p₀ - 1 + 1 = p₀ by omega, hp₀_zero]
          exact eq_neg_of_add_eq_zero_left h1
        have hz_eq : (2 ^ M0 - p₀) • z = z := by
          have h1 : (2 ^ M0 - p₀) • z + p₀ • z = (2 ^ M0) • z := by
            rw [← add_nsmul, show 2 ^ M0 - p₀ + p₀ = 2 ^ M0 by omega]
          rw [hp₀_zero, add_zero, h2M0_smul] at h1
          exact h1
        rw [hy_eq, hz_eq, sub_eq_add_neg]
      exact ⟨mOp, hmOp_mem, fun a b => ⟨by rw [hmOp_eval]; abel, by rw [hmOp_eval]; abel⟩⟩
  obtain ⟨mOp, hmOp_mem, hmOp_mal⟩ := hmal_ex
  exact isAffineModule_of_isAbelian_malcev hid hab hmOp_mem hmOp_mal

/-- Every finite affine module has a `p`-ary cyclic term operation for every prime `p > |A|`. -/
theorem exists_cyclic_of_isAffineModule {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (haff : 𝒜.IsAffineModule) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card A < p) :
    ∃ t : (Fin p → A) → A, t ∈ 𝒜.clone.ops p ∧ IsCyclic t := by
  classical
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨grp, R, hRing, hMod, hclone⟩ := haff
  let _ : AddCommGroup A := grp
  let _ : Ring R := hRing
  let _ : Module R A := hMod
  have hp0 : 0 < p := hp.pos
  have hcop : Nat.Coprime p (Fintype.card A) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
    have hle := Nat.le_of_dvd hpos hdvd
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  obtain ⟨u, v, huv⟩ : ∃ u : ℕ, ∃ v : ℕ, u * p = v * Fintype.card A + 1 := by
    let m : ℕ := Fintype.card A
    have hmpos : 0 < m := Fintype.card_pos_iff.mpr ⟨0⟩
    have hbez : (1 : ℤ) = (p : ℤ) * p.gcdA m + (m : ℤ) * p.gcdB m := by
      have h := Nat.gcd_eq_gcd_ab p m
      rwa [hcop.gcd_eq_one, Nat.cast_one] at h
    let uZ : ℤ := p.gcdA m % (m : ℤ)
    have huZ_nonneg : 0 ≤ uZ := Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hmpos.ne')
    let u : ℕ := uZ.toNat
    have hu_cast : (u : ℤ) = uZ := Int.toNat_of_nonneg huZ_nonneg
    have hmod_eq : ((u * p : ℕ) : ℤ) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (p.gcdA m) (m : ℤ)
      have h3 : ((u * p : ℕ) : ℤ) - 1 = (m : ℤ) * (-(p.gcdA m / m) * (p : ℤ) - p.gcdB m) := by
        push_cast; rw [hu_cast]
        have huZ_eq : uZ = p.gcdA m - (m : ℤ) * (p.gcdA m / m) := by linarith
        rw [huZ_eq]; linarith
      have hdvd : (m : ℤ) ∣ (1 : ℤ) - ((u * p : ℕ) : ℤ) :=
        ⟨(p.gcdA m / m) * (p : ℤ) + p.gcdB m, by linarith⟩
      exact Int.modEq_iff_dvd.mpr hdvd
    have hup_mod : u * p % m = 1 % m := by
      have h1 : (((u * p % m : ℕ) : ℤ)) = ((1 % m : ℕ) : ℤ) := by
        simpa only [Int.natCast_emod, Nat.cast_one] using hmod_eq
      exact Int.ofNat_inj.mp h1
    by_cases hm1 : m = 1
    · refine ⟨1, p - 1, ?_⟩
      change 1 * p = (p - 1) * m + 1
      rw [hm1]; omega
    · have h1lt : 1 < m := by omega
      rw [Nat.mod_eq_of_lt h1lt] at hup_mod
      refine ⟨u, (u * p) / m, ?_⟩
      have hdiv := Nat.div_add_mod (u * p) m
      rw [hup_mod] at hdiv
      change u * p = (u * p) / m * m + 1
      linarith
  let t : (Fin p → A) → A := fun x => ∑ i : Fin p, ((u : R) • x i)
  have ht_mem : t ∈ 𝒜.clone.ops p := by
    rw [hclone]
    change t ∈ (if p = 0 then ∅ else
      {f | ∃ r : Fin p → R, (∑ i, r i) = 1 ∧ ∀ x, f x = ∑ i, r i • x i})
    simp only [hp0.ne', ↓reduceIte, Set.mem_ofPred_eq]
    have hcard_zero : ∀ a : A, Fintype.card A • a = 0 := fun a => card_nsmul_eq_zero (x := a)
    refine ⟨fun i : Fin p => if i.1 = 0 then (1 : R) - ((p - 1 : ℕ) : R) * (u : R) else (u : R),
      ?_, fun x => ?_⟩
    · have hsum_ne0 : (∑ i ∈ Finset.univ.erase (⟨0, hp0⟩ : Fin p), (u : R)) =
          ((p - 1 : ℕ) : R) * (u : R) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp0⟩ : Fin p))]
      simp only [↓reduceIte]
      have hrest : (∑ i ∈ Finset.univ.erase (⟨0, hp0⟩ : Fin p),
          if i.1 = 0 then (1 : R) - ((p - 1 : ℕ) : R) * (u : R) else (u : R)) =
          ∑ i ∈ Finset.univ.erase (⟨0, hp0⟩ : Fin p), (u : R) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [hne]
      rw [hrest, hsum_ne0]
      abel
    · dsimp only [t]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte, sub_smul, one_smul]
        have hup : ((u * p : ℕ) : R) • x i = x i := by
          rw [Nat.cast_smul_eq_nsmul, huv, add_nsmul, mul_nsmul, one_nsmul, hcard_zero, zero_add]
        have hsplit : ((p - 1 : ℕ) : R) * (u : R) + (u : R) = ((u * p : ℕ) : R) := by
          have hnat : (p - 1) * u + u = u * p := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm u p]
            have : u ≤ p * u := Nat.le_mul_of_pos_left u hp0
            omega
          rw [← hnat]; push_cast; rfl
        have hsub_eq : x i - (((p - 1 : ℕ) : R) * (u : R)) • x i = (u : R) • x i := by
          calc x i - (((p - 1 : ℕ) : R) * (u : R)) • x i
              = ((u * p : ℕ) : R) • x i - (((p - 1 : ℕ) : R) * (u : R)) • x i := by rw [hup]
            _ = (((p - 1 : ℕ) : R) * (u : R) + (u : R)) • x i -
                  (((p - 1 : ℕ) : R) * (u : R)) • x i := by rw [← hsplit]
            _ = (((p - 1 : ℕ) : R) * (u : R)) • x i + (u : R) • x i -
                  (((p - 1 : ℕ) : R) * (u : R)) • x i := by rw [add_smul]
            _ = (u : R) • x i := by abel
        exact hsub_eq.symm
      · simp [hi]
  refine ⟨t, ht_mem, fun x => ?_⟩
  dsimp only [t]
  let e : Fin p ≃ Fin p :=
    { toFun := fun i => ⟨(i.1 + 1) % p, Nat.mod_lt _ hp0⟩
      invFun := fun i => ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ hp0⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp
        rw [Nat.mod_add_mod]
        have h1 : i.1 + 1 + (p - 1) = i.1 + p := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun i => by
        apply Fin.ext; dsimp
        rw [Nat.mod_add_mod]
        have h1 : i.1 + (p - 1) + 1 = i.1 + p := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
  exact (Equiv.sum_comp e (fun i => (u : R) • x i)).symm

end

end Papers.arxiv_2104_11808
