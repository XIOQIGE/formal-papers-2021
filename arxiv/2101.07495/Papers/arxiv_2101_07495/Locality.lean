module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.SpVarieties

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Local Varieties, Dartois–Paperman, and Proposition 3.4 (`arXiv:2101.07495`, Section 3.1)

Under standard Lean axioms, this module formalizes the Dartois–Paperman equivalence
`L(QV) = L(V * Mod)` for local varieties of finite monoids and Proposition 3.4:

* `modWreathLang_subset_prog_and_quasi`: `L(V * Mod) ⊆ P(V) ∩ Reg` and `L(V * Mod) ⊆ L(QV)` for
  every variety of finite monoids `V`.
* `corner_monoidDivides`: every local corner `f₀ M f₀` of a monoid `M` divides `M` as a monoid.
* `quasiLang_eq_modWreathLang_of_isLocal`: for every local variety `V`, `L(QV) = L(V * Mod)`
  (Dartois–Paperman, 2014).
* **Proposition 3.4 (`\label{prop-local}`,
  `\label{ptn:Regular_languages_local_sp-variety_of_finite_monoids}`)**: for every local
  `sp`-variety of finite monoids `V`, `P(V) ∩ Reg = L(QV)` (unconditionally).
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-! ### 1. Semidirect `Mod` Wreath Monoid and `L(V * Mod) ⊆ P(V) ∩ L(QV)` -/

private def addFinMod {k : ℕ} (hk : 0 < k) (r₁ r₂ : Fin k) : Fin k :=
  ⟨(r₁.val + r₂.val) % k, Nat.mod_lt _ hk⟩

private lemma addFinMod_assoc {k : ℕ} (hk : 0 < k) (a b c : Fin k) :
    addFinMod hk (addFinMod hk a b) c = addFinMod hk a (addFinMod hk b c) := by
  ext
  dsimp [addFinMod]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

@[ext]
private structure WreathMod (M : Type*) (k : ℕ) where
  fn : Fin k → M
  rem : Fin k

private instance instFiniteWreathMod (M : Type*) [Finite M] (k : ℕ) : Finite (WreathMod M k) :=
  Finite.of_injective (fun x : WreathMod M k ↦ (x.fn, x.rem)) fun _ _ h ↦
    WreathMod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

@[instance_reducible]
private def wreathModMonoid (M : Type*) [Monoid M] {k : ℕ} (hk : 0 < k) :
    Monoid (WreathMod M k) where
  mul p₁ p₂ := ⟨fun r ↦ p₁.fn r * p₂.fn (addFinMod hk r p₁.rem), addFinMod hk p₁.rem p₂.rem⟩
  one := ⟨fun _ ↦ 1, ⟨0, hk⟩⟩
  mul_assoc a b c := WreathMod.ext
    (funext fun r ↦ by
      change (a.fn r * b.fn (addFinMod hk r a.rem)) *
          c.fn (addFinMod hk r (addFinMod hk a.rem b.rem)) =
        a.fn r * (b.fn (addFinMod hk r a.rem) *
          c.fn (addFinMod hk (addFinMod hk r a.rem) b.rem))
      rw [mul_assoc, addFinMod_assoc])
    (addFinMod_assoc hk a.rem b.rem c.rem)
  one_mul a := WreathMod.ext
    (funext fun r ↦ by
      change 1 * a.fn (addFinMod hk r ⟨0, hk⟩) = a.fn r
      rw [one_mul]
      congr 1
      ext
      exact Nat.mod_eq_of_lt r.isLt)
    (by ext; change (0 + a.rem.val) % k =
      a.rem.val; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt a.rem.isLt)
  mul_one a := WreathMod.ext (funext fun r ↦ mul_one (a.fn r))
    (by ext; change (a.rem.val + 0) % k = a.rem.val; exact Nat.mod_eq_of_lt a.rem.isLt)

private lemma imageLength_mul_stabilityIndex {α M : Type*} [Monoid M] [Finite M]
    (φ : Stamp α M) : ∀ {m : ℕ}, 0 < m →
      φ.imageLength (m * φ.stabilityIndex) = φ.imageLength φ.stabilityIndex
  | 1, _ => by rw [Nat.one_mul]
  | m + 2, _ => by
    rw [show (m + 2) * φ.stabilityIndex = (m + 1) * φ.stabilityIndex + φ.stabilityIndex by
        rw [Nat.succ_mul],
      Stamp.imageLength_add, imageLength_mul_stabilityIndex φ (Nat.succ_pos m),
      ← Stamp.imageLength_add, ← Nat.two_mul, φ.imageLength_two_mul_stabilityIndex]

private lemma quasiLang_of_joint_congr {V : MonoidVariety} {α : Type}
    {L₁ L₂ L : _root_.Language α}
    (hq₁ : L₁ ∈ QuasiLang α V) (hq₂ : L₂ ∈ QuasiLang α V) (hreg : L.IsRegular)
    (hcongr : ∀ u₁ u₂ : List α,
      (syntacticStamp L₁).evalList u₁ = (syntacticStamp L₁).evalList u₂ →
      (syntacticStamp L₂).evalList u₁ = (syntacticStamp L₂).evalList u₂ →
      (syntacticStamp L).evalList u₁ = (syntacticStamp L).evalList u₂) :
    L ∈ QuasiLang α V := by
  rcases hq₁ with ⟨hreg₁, hV₁⟩
  rcases hq₂ with ⟨hreg₂, hV₂⟩
  refine ⟨hreg, ?_⟩
  let _ : Finite L₁.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₁).mp hreg₁
  let _ : Finite L₂.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₂).mp hreg₂
  let _ : Finite L.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  let η₁ := syntacticStamp L₁
  let η₂ := syntacticStamp L₂
  let η := syntacticStamp L
  let K := η₁.stabilityIndex * η₂.stabilityIndex * η.stabilityIndex
  have hK_pos : 0 < K :=
    Nat.mul_pos (Nat.mul_pos η₁.stabilityIndex_pos η₂.stabilityIndex_pos) η.stabilityIndex_pos
  have hmem12 : ∀ {w : List α}, w.length % K = 0 →
      η₁.evalList w ∈ η₁.stableSubmonoid ∧ η₂.evalList w ∈ η₂.stableSubmonoid ∧
        η.evalList w ∈ η.stableSubmonoid := fun {w} hmod ↦ by
    rcases Nat.eq_zero_or_pos w.length with h0 | hpos
    · rw [List.length_eq_zero_iff.mp h0]
      exact ⟨(Stamp.mem_stableSubmonoid_iff η₁ _).mpr (Or.inr η₁.evalList_nil),
        (Stamp.mem_stableSubmonoid_iff η₂ _).mpr (Or.inr η₂.evalList_nil),
        (Stamp.mem_stableSubmonoid_iff η _).mpr (Or.inr η.evalList_nil)⟩
    · have hdvd : K ∣ w.length := Nat.dvd_of_mod_eq_zero hmod
      let q := w.length / K
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hK_pos
      have hwK : w.length = q * K := (Nat.div_mul_cancel hdvd).symm
      have h1 : η₁.evalList w ∈
          η₁.imageLength ((q * η₂.stabilityIndex * η.stabilityIndex) * η₁.stabilityIndex) :=
        ⟨w, by change w.length = _; rw [hwK]; dsimp [K]; ac_rfl, rfl⟩
      rw [imageLength_mul_stabilityIndex η₁
        (Nat.mul_pos (Nat.mul_pos hq_pos η₂.stabilityIndex_pos) η.stabilityIndex_pos)] at h1
      have h2 : η₂.evalList w ∈
          η₂.imageLength ((q * η₁.stabilityIndex * η.stabilityIndex) * η₂.stabilityIndex) :=
        ⟨w, by change w.length = _; rw [hwK]; dsimp [K]; ac_rfl, rfl⟩
      rw [imageLength_mul_stabilityIndex η₂
        (Nat.mul_pos (Nat.mul_pos hq_pos η₁.stabilityIndex_pos) η.stabilityIndex_pos)] at h2
      have h3 : η.evalList w ∈
          η.imageLength ((q * η₁.stabilityIndex * η₂.stabilityIndex) * η.stabilityIndex) :=
        ⟨w, by change w.length = _; rw [hwK]; dsimp [K]; ac_rfl, rfl⟩
      rw [imageLength_mul_stabilityIndex η
        (Nat.mul_pos (Nat.mul_pos hq_pos η₁.stabilityIndex_pos) η₂.stabilityIndex_pos)] at h3
      exact ⟨(Stamp.mem_stableSubmonoid_iff η₁ _).mpr (Or.inl h1),
        (Stamp.mem_stableSubmonoid_iff η₂ _).mpr (Or.inl h2),
        (Stamp.mem_stableSubmonoid_iff η _).mpr (Or.inl h3)⟩
  let U : Submonoid (η₁.stableSubmonoid × η₂.stableSubmonoid) :=
    { carrier := {p | ∃ w : List α, w.length % K = 0 ∧
        η₁.evalList w = p.1.1 ∧ η₂.evalList w = p.2.1}
      one_mem' := ⟨[], rfl, η₁.evalList_nil, η₂.evalList_nil⟩
      mul_mem' := by
        rintro _ _ ⟨w₁, hw₁, h₁₁, h₁₂⟩ ⟨w₂, hw₂, h₂₁, h₂₂⟩
        exact ⟨w₁ ++ w₂, by rw [List.length_append, Nat.add_mod, hw₁, hw₂]; simp,
          by rw [η₁.evalList_append, h₁₁, h₂₁]; rfl,
          by rw [η₂.evalList_append, h₁₂, h₂₂]; rfl⟩ }
  classical
  let ψ : U →* η.stableSubmonoid :=
    { toFun := fun p ↦
        ⟨η.evalList (Classical.choose p.2), (hmem12 (Classical.choose_spec p.2).1).2.2⟩
      map_one' := Subtype.ext <| by
        have hspec := Classical.choose_spec U.one_mem
        exact (hcongr _ [] (hspec.2.1.trans η₁.evalList_nil.symm)
          (hspec.2.2.trans η₂.evalList_nil.symm)).trans η.evalList_nil
      map_mul' := fun p₁ p₂ ↦ Subtype.ext <| by
        have hmul_s := Classical.choose_spec (U.mul_mem p₁.2 p₂.2)
        have hs₁ := Classical.choose_spec p₁.2
        have hs₂ := Classical.choose_spec p₂.2
        refine (hcongr _ (Classical.choose p₁.2 ++ Classical.choose p₂.2) ?_ ?_).trans
          (η.evalList_append _ _)
        · rw [hmul_s.2.1, η₁.evalList_append, hs₁.2.1, hs₂.2.1]; rfl
        · rw [hmul_s.2.2, η₂.evalList_append, hs₁.2.2, hs₂.2.2]; rfl }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨m, hm⟩
    rcases (Stamp.mem_stableSubmonoid_iff η m).mp hm with hm | rfl
    · rw [← imageLength_mul_stabilityIndex η
        (Nat.mul_pos η₁.stabilityIndex_pos η₂.stabilityIndex_pos)] at hm
      rcases hm with ⟨w, hw, rfl⟩
      have hwK : w.length % K = 0 := by dsimp [K]; rw [hw, Nat.mod_self]
      let p : U := ⟨(⟨η₁.evalList w, (hmem12 hwK).1⟩, ⟨η₂.evalList w, (hmem12 hwK).2.1⟩),
        w, hwK, rfl, rfl⟩
      refine ⟨p, Subtype.ext ?_⟩
      have hspec := Classical.choose_spec p.2
      exact hcongr _ w hspec.2.1 hspec.2.2
    · exact ⟨1, map_one ψ⟩
  exact V.contains_of_divides (V.contains_prod hV₁ hV₂) ⟨U, ψ, hψ_surj⟩

/-- Every language in `L(V * Mod)` belongs to `P(V) ∩ Reg` and to `L(QV)`. -/
theorem modWreathLang_subset_prog_and_quasi {V : MonoidVariety} {α : Type}
    {L : _root_.Language α} (hL : ModWreathLang α V L) :
    L ∈ ProgVariety α V ∧ L.IsRegular ∧ L ∈ QuasiLang α V := by
  have hcl := lemma_simple_closure_P V
  induction hL with
  | @of_length_mod k hk S =>
    let L₀ : _root_.Language α := {w : List α | (⟨w.length % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S}
    change L₀ ∈ ProgVariety α V ∧ L₀.IsRegular ∧ L₀ ∈ QuasiLang α V
    have hprog : L₀ ∈ ProgVariety α V := by
      classical
      refine ⟨Unit, inferInstance, inferInstance, V.contains_of_subsingleton Unit, fun _ ↦ 0,
        polynomiallyBounded_iff_le.mpr ⟨0, 0, fun _ ↦ Nat.zero_le _⟩, fun n ↦ ?_⟩
      refine ⟨1, if (⟨n % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S then Set.univ else ∅,
        fun x ↦ ?_, Nat.zero_le _⟩
      rw [Language.slice_eq_true_iff]
      change (⟨(List.ofFn x).length % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S ↔ _
      simp only [List.length_ofFn, MonoidProgram.eval_one]
      split_ifs with hmem <;> simp [hmem]
    let _ : Monoid (WreathMod Unit k) := wreathModMonoid Unit hk
    let φ : FreeMonoid α →* WreathMod Unit k :=
      FreeMonoid.lift fun _ ↦ ⟨fun _ ↦ (), ⟨1 % k, Nat.mod_lt _ hk⟩⟩
    have hφ_rem : ∀ w : List α, (φ (FreeMonoid.ofList w)).rem =
      ⟨w.length % k, Nat.mod_lt _ hk⟩ := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w a ih =>
        have h1 : FreeMonoid.ofList (w ++ [a]) = FreeMonoid.ofList w * FreeMonoid.of a := by
          rw [FreeMonoid.ofList_append]; rfl
        rw [h1, map_mul]
        change addFinMod hk (φ (FreeMonoid.ofList w)).rem (φ (FreeMonoid.of a)).rem = _
        rw [ih, FreeMonoid.lift_eval_of]
        ext
        dsimp [addFinMod]
        rw [List.length_append, List.length_singleton, Nat.add_mod_mod, Nat.mod_add_mod]
    have hrec : ((φ ∘ FreeMonoid.ofList) ⁻¹' {p | p.rem ∈ S} : _root_.Language α) = L₀ := by
      ext w
      change (φ (FreeMonoid.ofList w)).rem ∈ S ↔ _
      rw [hφ_rem w]
      rfl
    have hreg : L₀.IsRegular := by
      rw [← hrec]
      exact _root_.Language.IsRegular.of_finite_monoid φ _
    refine ⟨hprog, hreg, hreg, ?_⟩
    let _ : Finite L₀.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₀).mp hreg
    let η := syntacticStamp L₀
    have hstab1 : ∀ u : List α, u.length = k * η.stabilityIndex → η.evalList u = 1 := by
      intro u hu
      change L₀.homSyntacticMonoid (FreeMonoid.ofList u) =
        L₀.homSyntacticMonoid (FreeMonoid.ofList [])
      rw [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
      intro x y
      change (⟨(x ++ u ++ y).length % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S ↔
        (⟨(x ++ [] ++ y).length % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S
      have hmod : (x ++ u ++ y).length % k = (x ++ [] ++ y).length % k := by
        simp only [List.length_append, List.length_nil, Nat.add_zero, hu]
        rw [show x.length + k * η.stabilityIndex + y.length =
          (x.length + y.length) + η.stabilityIndex * k by rw [Nat.mul_comm]; omega,
          Nat.add_mul_mod_self_right]
      simp only [hmod]
    have _ : Subsingleton η.stableSubmonoid := ⟨fun a b ↦ by
      have ha1 : a.1 = 1 := by
        rcases (Stamp.mem_stableSubmonoid_iff η a.1).mp a.2 with ha | ha
        · rw [← imageLength_mul_stabilityIndex η hk] at ha
          rcases ha with ⟨u, hu, hEq⟩
          exact hEq.symm.trans (hstab1 u hu)
        · exact ha
      have hb1 : b.1 = 1 := by
        rcases (Stamp.mem_stableSubmonoid_iff η b.1).mp b.2 with hb | hb
        · rw [← imageLength_mul_stabilityIndex η hk] at hb
          rcases hb with ⟨u, hu, hEq⟩
          exact hEq.symm.trans (hstab1 u hu)
        · exact hb
      exact Subtype.ext (ha1.trans hb1.symm)⟩
    exact V.contains_of_subsingleton _
  | @of_tagged k hk L' hreg' hV' =>
    let L₀ : _root_.Language α := {w : List α | tagMod k hk w ∈ L'}
    change L₀ ∈ ProgVariety α V ∧ L₀.IsRegular ∧ L₀ ∈ QuasiLang α V
    let M' := L'.SyntacticMonoid
    have _ : Finite M' := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg'
    let f' : FreeMonoid (α × Fin k) →* M' := L'.homSyntacticMonoid
    let F' : Set M' := (f' ∘ FreeMonoid.ofList) '' L'
    have hrec'_iff : ∀ z : List (α × Fin k), z ∈ L' ↔ f' (FreeMonoid.ofList z) ∈ F' := fun z ↦ by
      constructor
      · exact fun hz ↦ ⟨z, hz, rfl⟩
      · rintro ⟨y, hy, heq⟩
        have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
        simp only [List.nil_append, List.append_nil] at hmy
        exact hmy.mp hy
    have hprog : L₀ ∈ ProgVariety α V := by
      refine ⟨M', inferInstance, inferInstance, hV', id,
        polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n ↦ by simp⟩, fun n ↦ ?_⟩
      let P : MonoidProgram (Fin n) α M' :=
        FreeMonoid.ofList (List.ofFn fun i : Fin n ↦
          (⟨i, fun a ↦ f' (FreeMonoid.of (a, ⟨i.val % k, Nat.mod_lt _ hk⟩))⟩ :
            Instruction (Fin n) α M'))
      refine ⟨P, F', fun x ↦ ?_, by simp [P]⟩
      rw [Language.slice_eq_true_iff]
      change tagMod k hk (List.ofFn x) ∈ L' ↔ P.eval x ∈ F'
      rw [hrec'_iff]
      have heval : P.eval x = f' (FreeMonoid.ofList (tagMod k hk (List.ofFn x))) := by
        rw [MonoidProgram.eval_eq_prod]
        have hlift : ∀ z : List (α × Fin k),
            f' (FreeMonoid.ofList z) = (z.map (fun p ↦ f' (FreeMonoid.of p))).prod := by
          intro z
          induction z with
          | nil => simp
          | cons p z ih =>
            have h1 : FreeMonoid.ofList (p :: z) = FreeMonoid.of p * FreeMonoid.ofList z := rfl
            rw [h1, map_mul, ih, List.map_cons, List.prod_cons]
        rw [hlift, tagMod_ofFn k hk x]
        simp [P, Function.comp_def]
      rw [heval]
    let _ : Monoid (WreathMod M' k) := wreathModMonoid M' hk
    let φ : FreeMonoid α →* WreathMod M' k :=
      FreeMonoid.lift fun a ↦ ⟨fun r ↦ f' (FreeMonoid.of (a, r)), ⟨1 % k, Nat.mod_lt _ hk⟩⟩
    have hφ_eval : ∀ w : List α,
        (φ (FreeMonoid.ofList w)).rem = ⟨w.length % k, Nat.mod_lt _ hk⟩ ∧
          ∀ r : Fin k, (φ (FreeMonoid.ofList w)).fn r =
            f' (FreeMonoid.ofList (List.ofFn fun i : Fin w.length ↦
              (w[i], ⟨(r.val + i.val) % k, Nat.mod_lt _ hk⟩))) := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        refine ⟨rfl, fun r ↦ ?_⟩
        rw [show FreeMonoid.ofList ([] : List α) = 1 from rfl, map_one]
        simp
        rfl
      | append_singleton w a ih =>
        have h1 : FreeMonoid.ofList (w ++ [a]) = FreeMonoid.ofList w * FreeMonoid.of a := by
          rw [FreeMonoid.ofList_append]; rfl
        rw [h1, map_mul]
        refine ⟨?_, fun r ↦ ?_⟩
        · change addFinMod hk (φ (FreeMonoid.ofList w)).rem
            (φ (FreeMonoid.of a)).rem = ⟨(w ++ [a]).length % k, _⟩
          rw [ih.1, FreeMonoid.lift_eval_of]
          ext
          dsimp [addFinMod]
          rw [List.length_append, List.length_singleton, Nat.add_mod_mod, Nat.mod_add_mod]
        · change (φ (FreeMonoid.ofList w)).fn r *
            (φ (FreeMonoid.of a)).fn (addFinMod hk r (φ (FreeMonoid.ofList w)).rem) = _
          rw [ih.2 r, ih.1, FreeMonoid.lift_eval_of]
          have hsplit : (List.ofFn fun i : Fin (w ++ [a]).length ↦
              ((w ++ [a])[i], ⟨(r.val + i.val) % k, Nat.mod_lt _ hk⟩)) =
              (List.ofFn fun i : Fin w.length ↦
                (w[i], ⟨(r.val + i.val) % k, Nat.mod_lt _ hk⟩)) ++
              [(a, addFinMod hk r ⟨w.length % k, Nat.mod_lt _ hk⟩)] := by
            apply List.ext_getElem
            · simp
            · intro i hi₁ hi₂
              rw [List.getElem_ofFn]
              by_cases hlt : i < w.length
              · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt),
                  List.getElem_ofFn]
                simp [List.getElem_append_left hlt]
              · have hEq : i = w.length := by simp at hi₁; omega
                subst hEq
                rw [List.getElem_append_right (by simp)]
                simp [addFinMod, Nat.add_mod]
          rw [hsplit, FreeMonoid.ofList_append, map_mul]
          rfl
    have hrec : ((φ ∘ FreeMonoid.ofList) ⁻¹' {p | p.fn ⟨0, hk⟩ ∈ F'} : _root_.Language α) = L₀ := by
      ext w
      change (φ (FreeMonoid.ofList w)).fn ⟨0, hk⟩ ∈ F' ↔ tagMod k hk w ∈ L'
      rw [(hφ_eval w).2 ⟨0, hk⟩, hrec'_iff]
      have h0 : (List.ofFn fun i : Fin w.length ↦
          (w[i], (⟨(0 + i.val) % k, Nat.mod_lt _ hk⟩ : Fin k))) = tagMod k hk w := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          rw [List.getElem_ofFn, getElem_tagMod]
          simp
      rw [h0]
    have hreg : L₀.IsRegular := by
      rw [← hrec]
      exact _root_.Language.IsRegular.of_finite_monoid φ _
    refine ⟨hprog, hreg, hreg, ?_⟩
    let _ : Finite L₀.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₀).mp hreg
    let η := syntacticStamp L₀
    have hwell : ∀ w₁ w₂ : List α, φ (FreeMonoid.ofList w₁) = φ (FreeMonoid.ofList w₂) →
        η.evalList w₁ = η.evalList w₂ := by
      intro w₁ w₂ hEq
      change L₀.homSyntacticMonoid (FreeMonoid.ofList w₁) =
        L₀.homSyntacticMonoid (FreeMonoid.ofList w₂)
      rw [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
      intro x y
      rw [← hrec]
      change (φ (FreeMonoid.ofList (x ++ w₁ ++ y))).fn ⟨0, hk⟩ ∈ F' ↔
        (φ (FreeMonoid.ofList (x ++ w₂ ++ y))).fn ⟨0, hk⟩ ∈ F'
      simp only [FreeMonoid.ofList_append, map_mul, hEq]
    let ks := k * η.stabilityIndex
    have hks_pos : 0 < ks := Nat.mul_pos hk η.stabilityIndex_pos
    have hmod_k_of_ks : ∀ {n : ℕ}, n % ks = 0 → n % k = 0 := fun {n} hmod ↦
      Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_mul_right k η.stabilityIndex)
        (Nat.dvd_of_mod_eq_zero hmod))
    have hmem_stab_of_ks : ∀ {w : List α}, w.length % ks = 0 →
        η.evalList w ∈ η.stableSubmonoid := fun {w} hmod ↦ by
      rw [Stamp.mem_stableSubmonoid_iff]
      rcases Nat.eq_zero_or_pos w.length with h0 | hpos
      · rw [List.length_eq_zero_iff.mp h0]
        exact Or.inr η.evalList_nil
      · have hdvd : ks ∣ w.length := Nat.dvd_of_mod_eq_zero hmod
        let q := w.length / ks
        have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hks_pos
        have hw_len : w.length = (q * k) * η.stabilityIndex := by
          rw [Nat.mul_assoc]
          exact (Nat.div_mul_cancel hdvd).symm
        have hmem_img : η.evalList w ∈ η.imageLength ((q * k) * η.stabilityIndex) :=
          ⟨w, hw_len, rfl⟩
        rw [imageLength_mul_stabilityIndex η (Nat.mul_pos hq_pos hk)] at hmem_img
        exact Or.inl hmem_img
    let U₀ : Submonoid (Fin k → M') :=
      { carrier := {g | ∃ w : List α, w.length % ks = 0 ∧ (φ (FreeMonoid.ofList w)).fn = g}
        one_mem' := ⟨[], rfl, funext fun _ ↦ rfl⟩
        mul_mem' := by
          rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
          refine ⟨w₁ ++ w₂, by rw [List.length_append, Nat.add_mod, hw₁, hw₂]; simp, ?_⟩
          funext r
          rw [FreeMonoid.ofList_append, map_mul]
          change (φ (FreeMonoid.ofList w₁)).fn r *
            (φ (FreeMonoid.ofList w₂)).fn (addFinMod hk r (φ (FreeMonoid.ofList w₁)).rem) = _
          rw [(hφ_eval w₁).1]
          have hr : addFinMod hk r ⟨w₁.length % k, Nat.mod_lt _ hk⟩ = r := by
            ext
            dsimp [addFinMod]
            rw [hmod_k_of_ks hw₁, Nat.add_zero]
            exact Nat.mod_eq_of_lt r.isLt
          rw [hr]
          rfl }
    classical
    have hwellU : ∀ {w₁ w₂ : List α}, w₁.length % ks = 0 → w₂.length % ks = 0 →
        (φ (FreeMonoid.ofList w₁)).fn = (φ (FreeMonoid.ofList w₂)).fn →
        η.evalList w₁ = η.evalList w₂ := fun {w₁ w₂} hw₁ hw₂ hfst ↦
      hwell w₁ w₂ (WreathMod.ext hfst (by
        rw [(hφ_eval w₁).1, (hφ_eval w₂).1]
        ext
        dsimp
        rw [hmod_k_of_ks hw₁, hmod_k_of_ks hw₂]))
    let ψ : U₀ →* η.stableSubmonoid :=
      { toFun := fun g ↦
          ⟨η.evalList (Classical.choose g.2),
            hmem_stab_of_ks (Classical.choose_spec g.2).1⟩
        map_one' := Subtype.ext <|
          (hwellU (Classical.choose_spec U₀.one_mem).1 (rfl : [].length % ks = 0)
            (Classical.choose_spec U₀.one_mem).2).trans η.evalList_nil
        map_mul' := fun g₁ g₂ ↦ Subtype.ext <| by
          have hmul_spec := Classical.choose_spec (U₀.mul_mem g₁.2 g₂.2)
          have h₁ := Classical.choose_spec g₁.2
          have h₂ := Classical.choose_spec g₂.2
          have hcat_mod : (Classical.choose g₁.2 ++ Classical.choose g₂.2).length % ks = 0 := by
            rw [List.length_append, Nat.add_mod, h₁.1, h₂.1]; simp
          have hcat_fst : (φ (FreeMonoid.ofList
              (Classical.choose g₁.2 ++ Classical.choose g₂.2))).fn = (g₁ * g₂).1 := by
            funext r
            rw [FreeMonoid.ofList_append, map_mul]
            change (φ (FreeMonoid.ofList (Classical.choose g₁.2))).fn r *
              (φ (FreeMonoid.ofList (Classical.choose g₂.2))).fn
                (addFinMod hk r (φ (FreeMonoid.ofList (Classical.choose g₁.2))).rem) = _
            rw [(hφ_eval (Classical.choose g₁.2)).1]
            have hr : addFinMod hk r
                ⟨(Classical.choose g₁.2).length % k, Nat.mod_lt _ hk⟩ = r := by
              ext
              dsimp [addFinMod]
              rw [hmod_k_of_ks h₁.1, Nat.add_zero]
              exact Nat.mod_eq_of_lt r.isLt
            rw [hr, h₁.2, h₂.2]
            rfl
          exact (hwellU hmul_spec.1 hcat_mod (hmul_spec.2.trans hcat_fst.symm)).trans
            (η.evalList_append _ _) }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨m, hm⟩
      rcases (Stamp.mem_stableSubmonoid_iff η m).mp hm with hm | rfl
      · rw [← imageLength_mul_stabilityIndex η hk] at hm
        rcases hm with ⟨w, hw, rfl⟩
        have hw_mod : w.length % ks = 0 := by
          dsimp [ks]; rw [hw, Nat.mod_self]
        let g : U₀ := ⟨(φ (FreeMonoid.ofList w)).fn, w, hw_mod, rfl⟩
        refine ⟨g, Subtype.ext ?_⟩
        exact hwellU (Classical.choose_spec g.2).1 hw_mod (Classical.choose_spec g.2).2
      · exact ⟨1, map_one ψ⟩
    have hPi : V.Contains (Fin k → M') := V.contains_pi fun _ ↦ hV'
    exact V.contains_of_divides hPi ⟨U₀, ψ, hψ_surj⟩
  | @union L₁ L₂ _ _ ih₁ ih₂ =>
    have hreg := Cslib.Language.IsRegular.add ih₁.2.1 ih₂.2.1
    refine ⟨hcl.2.2.1 α ih₁.1 ih₂.1, hreg,
      quasiLang_of_joint_congr ih₁.2.2 ih₂.2.2 hreg fun u₁ u₂ h₁ h₂ ↦ ?_⟩
    change (L₁ + L₂).homSyntacticMonoid (FreeMonoid.ofList u₁) =
      (L₁ + L₂).homSyntacticMonoid (FreeMonoid.ofList u₂)
    rw [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
    intro x y
    have hm₁ := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp h₁) x y
    have hm₂ := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp h₂) x y
    exact Iff.trans (_root_.Language.mem_add L₁ L₂ _)
      (Iff.trans (or_congr hm₁ hm₂) (_root_.Language.mem_add L₁ L₂ _).symm)
  | @inter L₁ L₂ _ _ ih₁ ih₂ =>
    have hreg := Cslib.Language.IsRegular.inf ih₁.2.1 ih₂.2.1
    refine ⟨hcl.2.2.2.1 α ih₁.1 ih₂.1, hreg,
      quasiLang_of_joint_congr ih₁.2.2 ih₂.2.2 hreg fun u₁ u₂ h₁ h₂ ↦ ?_⟩
    change (L₁ ⊓ L₂).homSyntacticMonoid (FreeMonoid.ofList u₁) =
      (L₁ ⊓ L₂).homSyntacticMonoid (FreeMonoid.ofList u₂)
    rw [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
    intro x y
    have hm₁ := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp h₁) x y
    have hm₂ := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp h₂) x y
    exact and_congr hm₁ hm₂

/-! ### 2. Local Corners, Consolidated Sandwich Semigroup, Dartois–Paperman, and Proposition 3.4 -/

/-- Every local corner `f₀ M f₀` of a monoid `M` divides `M` as a monoid. -/
theorem corner_monoidDivides {M : Type*} [Monoid M] {f₀ : M} (hf₀ : IsIdempotentElem f₀) :
    MonoidDivides (Semigroup.Corner f₀ hf₀) M := by
  let U : Submonoid M :=
    { carrier := {u | u = 1 ∨ (f₀ * u = u ∧ u * f₀ = u)}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | ⟨ha₁, ha₂⟩) (rfl | ⟨hb₁, hb₂⟩)
        · exact Or.inl (one_mul 1)
        · rw [one_mul]; exact Or.inr ⟨hb₁, hb₂⟩
        · rw [mul_one]; exact Or.inr ⟨ha₁, ha₂⟩
        · exact Or.inr ⟨by rw [← mul_assoc, ha₁], by rw [mul_assoc, hb₂]⟩ }
  let g : U →* Semigroup.Corner f₀ hf₀ :=
    { toFun := fun u ↦ Semigroup.Corner.compress hf₀ u.1
      map_one' := Semigroup.Corner.ext (by
        change f₀ * 1 * f₀ = f₀
        rw [mul_one]
        exact hf₀)
      map_mul' := fun a b ↦ Semigroup.Corner.ext (by
        have hf₀' : f₀ * f₀ = f₀ := hf₀
        change f₀ * (a.1 * b.1) * f₀ = (f₀ * a.1 * f₀) * (f₀ * b.1 * f₀)
        rcases a.2 with ha | ⟨ha₁, ha₂⟩ <;> rcases b.2 with hb | ⟨hb₁, hb₂⟩
        · rw [ha, hb]; simp only [mul_one, hf₀']
        · rw [ha]; simp only [one_mul, mul_one, hf₀', hb₁, hb₂]
        · rw [hb]; simp only [mul_one, hf₀', ha₁, ha₂]
        · simp only [ha₁, ha₂, hb₁, hb₂]; rw [← mul_assoc, ha₁, mul_assoc, hb₂]) }
  refine ⟨U, g, fun c ↦ ⟨⟨c.val, Or.inr ⟨c.mul_left, c.mul_right⟩⟩, Semigroup.Corner.ext ?_⟩⟩
  change f₀ * c.val * f₀ = c.val
  rw [c.mul_left, c.mul_right]

private inductive DelayWreathBounded (β : Type) (V : MonoidVariety) (d : ℕ) :
    _root_.Language β → Prop
  | of_last_letters {k : ℕ} (hkd : k ≤ d) (S : Set (BoundedWord β k)) :
      DelayWreathBounded β V d {w | lastLetters k w ∈ S}
  | of_tagged {k : ℕ} (hkd : k ≤ d) {L' : _root_.Language (β × BoundedWord β k)}
      (hreg : L'.IsRegular) (hV : V.Contains L'.SyntacticMonoid) :
      DelayWreathBounded β V d {w | tagPrev k w ∈ L'}
  | union {L₁ L₂ : _root_.Language β} :
      DelayWreathBounded β V d L₁ → DelayWreathBounded β V d L₂ →
        DelayWreathBounded β V d (L₁ + L₂)
  | inter {L₁ L₂ : _root_.Language β} :
      DelayWreathBounded β V d L₁ → DelayWreathBounded β V d L₂ →
        DelayWreathBounded β V d (L₁ ⊓ L₂)

private lemma DelayWreathBounded.mono {β : Type} {V : MonoidVariety} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) {L : _root_.Language β} (h : DelayWreathBounded β V d₁ L) :
    DelayWreathBounded β V d₂ L := by
  induction h with
  | of_last_letters hkd S => exact .of_last_letters (le_trans hkd hd) S
  | of_tagged hkd hreg hV => exact .of_tagged (le_trans hkd hd) hreg hV
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂
  | inter _ _ ih₁ ih₂ => exact .inter ih₁ ih₂

private lemma exists_delayWreathBounded {β : Type} {V : MonoidVariety} {L : _root_.Language β}
    (h : DelayWreathLang β V L) : ∃ d : ℕ, 0 < d ∧ DelayWreathBounded β V d L := by
  induction h with
  | of_last_letters k S =>
    exact ⟨k + 1, Nat.succ_pos k, .of_last_letters (Nat.le_succ k) S⟩
  | of_tagged k hreg hV =>
    exact ⟨k + 1, Nat.succ_pos k, .of_tagged (Nat.le_succ k) hreg hV⟩
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁, h₁⟩
    rcases ih₂ with ⟨d₂, _, h₂⟩
    exact ⟨max d₁ d₂, lt_of_lt_of_le hd₁ (Nat.le_max_left d₁ d₂),
      .union (h₁.mono (Nat.le_max_left d₁ d₂)) (h₂.mono (Nat.le_max_right d₁ d₂))⟩
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁, h₁⟩
    rcases ih₂ with ⟨d₂, _, h₂⟩
    exact ⟨max d₁ d₂, lt_of_lt_of_le hd₁ (Nat.le_max_left d₁ d₂),
      .inter (h₁.mono (Nat.le_max_left d₁ d₂)) (h₂.mono (Nat.le_max_right d₁ d₂))⟩

private lemma tagPrev_append_of_replicate {β : Type*} {k d : ℕ} (hkd : k ≤ d)
    (pref : List β) (δ : β) (B : List β) :
    tagPrev k (pref ++ List.replicate d δ ++ B) =
      tagPrev k (pref ++ List.replicate d δ) ++
        (tagPrev k (List.replicate d δ ++ B)).drop d := by
  let A := pref ++ List.replicate d δ
  change tagPrev k (A ++ B) = tagPrev k A ++ (tagPrev k (List.replicate d δ ++ B)).drop d
  apply List.ext_getElem
  · simp [A, Nat.add_assoc]
  · intro i hi₁ hi₂
    rw [getElem_tagPrev]
    by_cases hlt : i < A.length
    · conv_rhs =>
        rw [List.getElem_append_left (by rw [length_tagPrev]; exact hlt), getElem_tagPrev]
      have htake : (A ++ B).take i = A.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
      refine Prod.ext (List.getElem_append_left hlt) (Subtype.ext ?_)
      simp only [htake]
    · have hge : A.length ≤ i := Nat.not_lt.mp hlt
      let j := i - A.length
      have hiAB : i < (A ++ B).length := by simpa only [length_tagPrev] using hi₁
      have hjB : j < B.length := by
        rw [List.length_append] at hiAB
        omega
      conv_rhs =>
        rw [List.getElem_append_right (by rw [length_tagPrev]; exact hge),
          List.getElem_drop, getElem_tagPrev]
      have hidx_drop : d + (i - (tagPrev k A).length) = d + j := by
        rw [length_tagPrev]
      have hrepB : d + j < (List.replicate d δ ++ B).length := by
        rw [List.length_append, List.length_replicate]
        exact Nat.add_lt_add_left hjB d
      have hfst : (A ++ B)[i]'hiAB = (List.replicate d δ ++ B)[d + j]'hrepB := by
        have h1 : (A ++ B)[i]'hiAB = B[j]'hjB := List.getElem_append_right hge
        have h2 : (List.replicate d δ ++ B)[d + j]'hrepB = B[j]'hjB := by
          rw [List.getElem_append_right
            (by rw [List.length_replicate]; exact Nat.le_add_right d j)]
          congr 1
          rw [List.length_replicate, Nat.add_sub_cancel_left]
        exact h1.trans h2.symm
      have hsnd : ((A ++ B).take i).drop (i - k) =
          ((List.replicate d δ ++ B).take (d + j)).drop (d + j - k) := by
        have hA_len : A.length = pref.length + d := by simp [A]
        have hidx1 : i = pref.length + (d + j) := by omega
        have hidx2 : i - k = pref.length + (d + j - k) := by omega
        have hAB : A ++ B = pref ++ (List.replicate d δ ++ B) := by simp [A, List.append_assoc]
        rw [hAB, hidx2, hidx1, List.take_add, List.take_left, List.drop_left,
          ← List.drop_drop, List.drop_left]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · simpa only [hidx_drop] using hfst
      · simpa only [hidx_drop] using hsnd

private lemma mod_zero_of_add_mod_eq {s a m : ℕ} (hs : 0 < s) (ha : a < s)
    (h : (a + m) % s = a) : m % s = 0 := by
  have hlt : m % s < s := Nat.mod_lt _ hs
  have h2 : (a + m % s) % s = a := by rw [Nat.add_mod_mod, h]
  by_cases hlt_s : a + m % s < s
  · rw [Nat.mod_eq_of_lt hlt_s] at h2; omega
  · have hge_s : s ≤ a + m % s := Nat.not_lt.mp hlt_s
    rw [← Nat.sub_add_cancel hge_s, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
    omega

@[ext]
private structure SandwichTriple {α M : Type*} [Monoid M] (η : Stamp α M) (s : ℕ) where
  src : Fin s
  val : M
  dst : Fin s
  valid : ∃ u : List α, (src.val + u.length) % s = dst.val ∧ η.evalList u = val

private def padLenMod {s : ℕ} (q p : Fin s) : ℕ :=
  (s + p.val - q.val) % s

private lemma add_padLenMod {s : ℕ} (q p : Fin s) : (q.val + padLenMod q p) % s = p.val := by
  dsimp [padLenMod]
  rw [Nat.add_mod_mod]
  have hEq : q.val + (s + p.val - q.val) = p.val + 1 * s := by omega
  rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]

private instance instFiniteSandwichTriple {α M : Type*} [Monoid M] [Finite M]
    (η : Stamp α M) (s : ℕ) : Finite (SandwichTriple η s) :=
  Finite.of_injective (fun t : SandwichTriple η s ↦ (t.src, t.val, t.dst)) fun _ _ h ↦
    SandwichTriple.ext (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.1) h)
      (congrArg (fun p ↦ p.2.2) h)

@[instance_reducible]
private def sandwichSemigroup {α M : Type*} [Monoid M] (η : Stamp α M) {s : ℕ} (a₀ : α) :
    Semigroup (SandwichTriple η s) where
  mul x y :=
    { src := x.src
      val := x.val * η.evalList (List.replicate (padLenMod x.dst y.src) a₀) * y.val
      dst := y.dst
      valid := by
        rcases x.valid with ⟨ux, hux_len, hux_val⟩
        rcases y.valid with ⟨uy, huy_len, huy_val⟩
        refine ⟨ux ++ List.replicate (padLenMod x.dst y.src) a₀ ++ uy, ?_, ?_⟩
        · simp only [List.length_append, List.length_replicate]
          have h1 : (x.src.val + ux.length + padLenMod x.dst y.src) % s = y.src.val := by
            rw [← Nat.mod_add_mod, hux_len, add_padLenMod]
          have h2 : x.src.val + (ux.length + padLenMod x.dst y.src + uy.length) =
              (x.src.val + ux.length + padLenMod x.dst y.src) + uy.length := by omega
          rw [h2, ← Nat.mod_add_mod, h1, huy_len]
        · simp [Stamp.evalList_append, hux_val, huy_val, mul_assoc] }
  mul_assoc a b c := SandwichTriple.ext rfl
    (by
      change (a.val * η.evalList (List.replicate (padLenMod a.dst b.src) a₀) * b.val) *
          η.evalList (List.replicate (padLenMod b.dst c.src) a₀) * c.val =
        a.val * η.evalList (List.replicate (padLenMod a.dst b.src) a₀) *
          (b.val * η.evalList (List.replicate (padLenMod b.dst c.src) a₀) * c.val)
      simp only [mul_assoc])
    rfl

private lemma sandwichSemigroup_isLocally {V : MonoidVariety} {α M : Type*} [Monoid M] [Finite M]
    (η : Stamp α M) (a₀ : α) (hVM' : V.Contains η.stableSubmonoid) :
    @MonoidVariety.IsLocally V (SandwichTriple η η.stabilityIndex)
      (sandwichSemigroup η a₀) := by
  let _ : Semigroup (SandwichTriple η η.stabilityIndex) := sandwichSemigroup η a₀
  intro e he
  let s := η.stabilityIndex
  have hs : 0 < s := η.stabilityIndex_pos
  have hmem_stab_of_mod0 : ∀ {v : List α}, v.length % s = 0 →
      η.evalList v ∈ η.stableSubmonoid := fun {v} hv0 ↦ by
    rw [Stamp.mem_stableSubmonoid_iff]
    rcases Nat.eq_zero_or_pos v.length with h0 | hpos
    · rw [List.length_eq_zero_iff.mp h0]; exact Or.inr η.evalList_nil
    · have hdvd : s ∣ v.length := Nat.dvd_of_mod_eq_zero hv0
      let q := v.length / s
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hs
      have hv_len : v.length = q * s := (Nat.div_mul_cancel hdvd).symm
      have hmem_img : η.evalList v ∈ η.imageLength (q * s) := ⟨v, hv_len, rfl⟩
      rw [imageLength_mul_stabilityIndex η hq_pos] at hmem_img
      exact Or.inl hmem_img
  let pad_ep := List.replicate (padLenMod e.dst e.src) a₀
  let p_ep := η.evalList pad_ep
  have hmem_corner : ∀ t : SandwichTriple η η.stabilityIndex, t.src = e.src → t.dst = e.dst →
      t.val * p_ep ∈ η.stableSubmonoid := fun t hsrc hdst ↦ by
    rcases t.valid with ⟨ut, hut_len, hut_val⟩
    rw [hsrc, hdst] at hut_len
    have hsum : (e.src.val + (ut ++ pad_ep).length) % s = e.src.val := by
      simp only [List.length_append, pad_ep, List.length_replicate]
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, hut_len, add_padLenMod]
    have hmod0 : (ut ++ pad_ep).length % s = 0 := mod_zero_of_add_mod_eq hs e.src.isLt hsum
    have hEq : t.val * p_ep = η.evalList (ut ++ pad_ep) := by
      rw [Stamp.evalList_append, hut_val]
    rw [hEq]
    exact hmem_stab_of_mod0 hmod0
  let f₀ : η.stableSubmonoid := ⟨e.val * p_ep, hmem_corner e rfl rfl⟩
  have hee_val : e.val * p_ep * e.val = e.val := congrArg SandwichTriple.val he
  have hf₀_idem : IsIdempotentElem f₀ := Subtype.ext (by
    change (e.val * p_ep) * (e.val * p_ep) = e.val * p_ep
    rw [← mul_assoc, hee_val])
  let Φ : Semigroup.Corner e he →* Semigroup.Corner f₀ hf₀_idem :=
    { toFun := fun c ↦
        { val := ⟨c.val.val * p_ep, hmem_corner c.val
            (congrArg SandwichTriple.src c.mul_left).symm
            (congrArg SandwichTriple.dst c.mul_right).symm⟩
          mul_left := Subtype.ext (by
            have hc_src : c.val.src = e.src := (congrArg SandwichTriple.src c.mul_left).symm
            have hl : e.val * p_ep * c.val.val = c.val.val := by
              have h := congrArg SandwichTriple.val c.mul_left
              change e.val * η.evalList (List.replicate (padLenMod e.dst c.val.src) a₀) *
                c.val.val = c.val.val at h
              rwa [hc_src] at h
            change (e.val * p_ep) * (c.val.val * p_ep) = c.val.val * p_ep
            rw [← mul_assoc, hl])
          mul_right := Subtype.ext (by
            have hc_dst : c.val.dst = e.dst := (congrArg SandwichTriple.dst c.mul_right).symm
            have hr : c.val.val * p_ep * e.val = c.val.val := by
              have h := congrArg SandwichTriple.val c.mul_right
              change c.val.val * η.evalList (List.replicate (padLenMod c.val.dst e.src) a₀) *
                e.val = c.val.val at h
              rwa [hc_dst] at h
            change (c.val.val * p_ep) * (e.val * p_ep) = c.val.val * p_ep
            rw [← mul_assoc, hr]) }
      map_one' := rfl
      map_mul' := fun c₁ c₂ ↦ Semigroup.Corner.ext <| Subtype.ext (by
        have hc₁_dst : c₁.val.dst = e.dst :=
          (congrArg SandwichTriple.dst c₁.mul_right).symm
        have hc₂_src : c₂.val.src = e.src :=
          (congrArg SandwichTriple.src c₂.mul_left).symm
        change (c₁.val.val * η.evalList (List.replicate (padLenMod c₁.val.dst c₂.val.src) a₀) *
            c₂.val.val) * p_ep = (c₁.val.val * p_ep) * (c₂.val.val * p_ep)
        rw [hc₁_dst, hc₂_src]
        simp [p_ep, pad_ep, mul_assoc]) }
  have hΦ_inj : Function.Injective Φ := fun c₁ c₂ hEq ↦ by
    have hval : c₁.val.val * p_ep = c₂.val.val * p_ep := congrArg (fun z ↦ z.val.1) hEq
    have hsrc₁ : c₁.val.src = e.src := (congrArg SandwichTriple.src c₁.mul_left).symm
    have hsrc₂ : c₂.val.src = e.src := (congrArg SandwichTriple.src c₂.mul_left).symm
    have hdst₁ : c₁.val.dst = e.dst := (congrArg SandwichTriple.dst c₁.mul_right).symm
    have hdst₂ : c₂.val.dst = e.dst := (congrArg SandwichTriple.dst c₂.mul_right).symm
    have hr₁ : c₁.val.val * p_ep * e.val = c₁.val.val := by
      have h := congrArg SandwichTriple.val c₁.mul_right
      change c₁.val.val * η.evalList (List.replicate (padLenMod c₁.val.dst e.src) a₀) *
        e.val = c₁.val.val at h
      rwa [hdst₁] at h
    have hr₂ : c₂.val.val * p_ep * e.val = c₂.val.val := by
      have h := congrArg SandwichTriple.val c₂.mul_right
      change c₂.val.val * η.evalList (List.replicate (padLenMod c₂.val.dst e.src) a₀) *
        e.val = c₂.val.val at h
      rwa [hdst₂] at h
    have hm_eq : c₁.val.val = c₂.val.val := by rw [← hr₁, ← hr₂, hval]
    exact Semigroup.Corner.ext <|
      SandwichTriple.ext (hsrc₁.trans hsrc₂.symm) hm_eq (hdst₁.trans hdst₂.symm)
  exact V.contains_of_divides hVM'
    (MonoidDivides.trans (MonoidDivides.of_injective Φ hΦ_inj)
      (corner_monoidDivides hf₀_idem))

/-- **Dartois–Paperman (forward inclusion)**: if `V` is local (`IsLocal V`), then for every finite
non-empty alphabet `α`, `L(QV) ⊆ L(V * Mod)`. -/
theorem quasiLang_subset_modWreathLang_of_isLocal {V : MonoidVariety} (hloc : IsLocal V)
    (α : Type) [Finite α] [Nonempty α] :
    QuasiLang α V ⊆ {L | ModWreathLang α V L} := by
  rintro L ⟨hreg, hVM'⟩
  classical
  let _ : Finite L.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  let η := syntacticStamp L
  let s := η.stabilityIndex
  have hs : 0 < s := η.stabilityIndex_pos
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let T := SandwichTriple η s
  let _ : Semigroup T := sandwichSemigroup η a₀
  have _ : Nonempty T :=
    ⟨⟨⟨0, hs⟩, 1, ⟨0, hs⟩, [], by simp [Nat.mod_eq_of_lt hs], η.evalList_nil⟩⟩
  have hTLV : V.localSemigroupVariety.Contains T :=
    (V.contains_localSemigroupVariety_iff T).mpr (sandwichSemigroup_isLocally η a₀ hVM')
  let Δ := (α × Fin s) ⊕ Fin s
  have _ : Finite Δ := inferInstance
  have _ : Nonempty Δ := ⟨Sum.inr ⟨0, hs⟩⟩
  let stepΔ : Δ → T
    | .inl (a, p) =>
        ⟨p, η.evalList [a], ⟨(p.val + 1) % s, Nat.mod_lt _ hs⟩, [a], rfl, rfl⟩
    | .inr p =>
        ⟨p, 1, p, [], by simp [Nat.mod_eq_of_lt p.isLt], η.evalList_nil⟩
  let liftT : FreeMonoid Δ →* WithOne T := FreeMonoid.lift (WithOne.coe ∘ stepΔ)
  let FL : Set L.SyntacticMonoid := (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L
  have hFL_iff : ∀ w : List α, η.evalList w ∈ FL ↔ w ∈ L := fun w ↦ by
    constructor
    · rintro ⟨y, hy, heq⟩
      have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
      simp only [List.nil_append, List.append_nil] at hmy
      exact hmy.mp hy
    · intro hw
      exact ⟨w, hw, rfl⟩
  have hslice_r : ∀ r : Fin s,
      ModWreathLang α V {w : List α | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ w ∈ L} := by
    intro r
    let Fr : Set (WithOne T) :=
      WithOne.coe '' {t : T | t.src = ⟨0, hs⟩ ∧ t.dst = r ∧ t.val ∈ FL}
    let Kr : _root_.Language Δ := (liftT ∘ FreeMonoid.ofList) ⁻¹' Fr
    have _ : Finite (WithOne T) := SemigroupWithOne.finite_withOne T
    have hKr_reg : Kr.IsRegular := _root_.Language.IsRegular.of_finite_monoid liftT Fr
    have hliftT_ne : ∀ {Z : List Δ}, Z ≠ [] →
        ∃ t : T, liftT (FreeMonoid.ofList Z) = WithOne.coe t := by
      intro Z hZ
      induction Z with
      | nil => exact absurd rfl hZ
      | cons x rest ih =>
        rcases rest with _ | ⟨y, rest'⟩
        · exact ⟨stepΔ x, FreeMonoid.lift_eval_of _ x⟩
        · obtain ⟨t', ht'⟩ := ih (List.cons_ne_nil y rest')
          refine ⟨stepΔ x * t', ?_⟩
          have h1 : FreeMonoid.ofList (x :: y :: rest') =
              FreeMonoid.of x * FreeMonoid.ofList (y :: rest') := rfl
          rw [h1, map_mul, FreeMonoid.lift_eval_of, ht']
          exact (WithOne.coe_mul (stepΔ x) t').symm
    have hKr_div : SemigroupDivides (SyntacticSemigroup Kr) T := by
      have hwellT : ∀ Z₁ Z₂ : List Δ,
          liftT (FreeMonoid.ofList Z₁) = liftT (FreeMonoid.ofList Z₂) →
          Kr.homSyntacticMonoid (FreeMonoid.ofList Z₁) =
            Kr.homSyntacticMonoid (FreeMonoid.ofList Z₂) := by
        intro Z₁ Z₂ hEq
        rw [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
        intro X Y
        change liftT (FreeMonoid.ofList (X ++ Z₁ ++ Y)) ∈ Fr ↔
          liftT (FreeMonoid.ofList (X ++ Z₂ ++ Y)) ∈ Fr
        simp only [FreeMonoid.ofList_append, map_mul, hEq]
      let U_T : Subsemigroup T :=
        { carrier := {t | ∃ Z : List Δ, Z ≠ [] ∧ liftT (FreeMonoid.ofList Z) = WithOne.coe t}
          mul_mem' := by
            rintro _ _ ⟨Z₁, hZ₁, h₁⟩ ⟨Z₂, _, h₂⟩
            refine ⟨Z₁ ++ Z₂, List.append_ne_nil_of_left_ne_nil hZ₁ Z₂, ?_⟩
            rw [FreeMonoid.ofList_append, map_mul, h₁, h₂, ← WithOne.coe_mul] }
      let gT : U_T →ₙ* SyntacticSemigroup Kr :=
        { toFun := fun u ↦
            ⟨Kr.homSyntacticMonoid (FreeMonoid.ofList (Classical.choose u.2)),
              Classical.choose u.2, (Classical.choose_spec u.2).1, rfl⟩
          map_mul' := fun u₁ u₂ ↦ Subtype.ext (by
            have hm := Classical.choose_spec (U_T.mul_mem u₁.2 u₂.2)
            have h₁ := Classical.choose_spec u₁.2
            have h₂ := Classical.choose_spec u₂.2
            have hEq : liftT (FreeMonoid.ofList (Classical.choose (U_T.mul_mem u₁.2 u₂.2))) =
                liftT (FreeMonoid.ofList (Classical.choose u₁.2 ++ Classical.choose u₂.2)) := by
              rw [hm.2, FreeMonoid.ofList_append, map_mul, h₁.2, h₂.2, WithOne.coe_mul]
            exact (hwellT _ _ hEq).trans
              (by rw [FreeMonoid.ofList_append, map_mul]; rfl)) }
      refine ⟨U_T, gT, ?_⟩
      rintro ⟨q, Z, hZ, rfl⟩
      obtain ⟨t, ht⟩ := hliftT_ne hZ
      let u : U_T := ⟨t, Z, hZ, ht⟩
      refine ⟨u, Subtype.ext ?_⟩
      exact hwellT _ Z ((Classical.choose_spec u.2).2.trans ht.symm)
    have hKr_LV : V.localSemigroupVariety.Contains (SyntacticSemigroup Kr) :=
      V.localSemigroupVariety.contains_of_divides hTLV hKr_div
    have hKr_delay : DelayWreathLang Δ V Kr := by
      have hmem : Kr ∈ SemigroupVarietyLang Δ V.localSemigroupVariety := ⟨hKr_reg, hKr_LV⟩
      rwa [← hloc Δ] at hmem
    obtain ⟨d, hd_pos, hKr_bdd⟩ := exists_delayWreathBounded hKr_delay
    let blockΔ : α × Fin s → List Δ := fun ap ↦
      [Sum.inl ap] ++ List.replicate d (Sum.inr ⟨(ap.2.val + 1) % s, Nat.mod_lt _ hs⟩)
    let padWord : List α → List Δ := fun w ↦
      List.replicate d (Sum.inr ⟨0, hs⟩) ++ (tagMod s hs w).flatMap blockΔ
    have hpadLen_self : ∀ p : Fin s, padLenMod p p = 0 := fun p ↦ by
      dsimp [padLenMod]
      rw [show s + p.val - p.val = s by omega, Nat.mod_self]
    have hrep_inr : ∀ (m : ℕ) (_ : 0 < m) (p : Fin s),
        liftT (FreeMonoid.ofList (List.replicate m (Sum.inr p))) =
          WithOne.coe ⟨p, 1, p, [], by simp [Nat.mod_eq_of_lt p.isLt], η.evalList_nil⟩ := by
      intro m hm p
      induction m with
      | zero => exact absurd rfl (Nat.ne_of_gt hm)
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm'
        · exact FreeMonoid.lift_eval_of _ (Sum.inr p)
        · rw [List.replicate_succ]
          have h1 : FreeMonoid.ofList ((Sum.inr p : Δ) :: List.replicate m (Sum.inr p)) =
              FreeMonoid.of (Sum.inr p : Δ) *
                FreeMonoid.ofList (List.replicate m (Sum.inr p : Δ)) := rfl
          rw [h1, map_mul, FreeMonoid.lift_eval_of, ih hm']
          dsimp [Function.comp_def]
          rw [← WithOne.coe_mul]
          congr 1
          refine SandwichTriple.ext rfl ?_ rfl
          change 1 * η.evalList (List.replicate (padLenMod p p) a₀) * 1 = 1
          simp [hpadLen_self p]
    have hpadWord_eval : ∀ w : List α,
        (∃ pref : List Δ, padWord w =
          pref ++ List.replicate d (Sum.inr ⟨w.length % s, Nat.mod_lt _ hs⟩)) ∧
        liftT (FreeMonoid.ofList (padWord w)) =
          WithOne.coe ⟨⟨0, hs⟩, η.evalList w, ⟨w.length % s, Nat.mod_lt _ hs⟩, w,
            by simp, rfl⟩ := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        have hpad0 : padWord [] = List.replicate d (Sum.inr ⟨0, hs⟩) := by
          simp [padWord]
        refine ⟨⟨[], by simp [hpad0]⟩, ?_⟩
        rw [hpad0]
        exact hrep_inr d hd_pos ⟨0, hs⟩
      | append_singleton w a ih =>
        have hpad_app : padWord (w ++ [a]) =
            padWord w ++ blockΔ (a, ⟨w.length % s, Nat.mod_lt _ hs⟩) := by
          simp [padWord, tagMod_append_singleton, List.flatMap_append, List.append_assoc]
        have hmod_next : (w.length % s + 1) % s = (w ++ [a]).length % s := by
          rw [List.length_append, List.length_singleton, Nat.mod_add_mod]
        refine ⟨?_, ?_⟩
        · refine ⟨padWord w ++ [Sum.inl (a, ⟨w.length % s, Nat.mod_lt _ hs⟩)], ?_⟩
          rw [hpad_app]
          dsimp [blockΔ]
          simp [hmod_next, List.append_assoc]
        · rw [hpad_app, FreeMonoid.ofList_append, map_mul, ih.2]
          have hblk : FreeMonoid.ofList (blockΔ (a, ⟨w.length % s, Nat.mod_lt _ hs⟩)) =
              FreeMonoid.ofList [Sum.inl (a, ⟨w.length % s, Nat.mod_lt _ hs⟩)] *
                FreeMonoid.ofList
                  (List.replicate d (Sum.inr ⟨(w.length % s + 1) % s, Nat.mod_lt _ hs⟩)) := by
            dsimp only [blockΔ]
            rw [FreeMonoid.ofList_append]
          rw [hblk, map_mul]
          have hinl : liftT (FreeMonoid.ofList [Sum.inl (a, ⟨w.length % s, Nat.mod_lt _ hs⟩)]) =
              WithOne.coe (stepΔ (Sum.inl (a, ⟨w.length % s, Nat.mod_lt _ hs⟩))) :=
            FreeMonoid.lift_eval_of _ _
          rw [hinl, hrep_inr d hd_pos, ← WithOne.coe_mul, ← WithOne.coe_mul]
          congr 1
          let p_cur : Fin s := ⟨w.length % s, Nat.mod_lt _ hs⟩
          let q_next : Fin s := ⟨(w.length % s + 1) % s, Nat.mod_lt _ hs⟩
          refine SandwichTriple.ext rfl ?_ (Fin.ext hmod_next)
          change η.evalList w * η.evalList (List.replicate (padLenMod p_cur p_cur) a₀) *
              (η.evalList [a] * η.evalList (List.replicate (padLenMod q_next q_next) a₀) * 1) =
            η.evalList (w ++ [a])
          simp [hpadLen_self, Stamp.evalList_append]
    have hpadWord_iff : ∀ w : List α,
        (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r →
          (padWord w ∈ Kr ↔ w ∈ L) := by
      intro w hwr
      change liftT (FreeMonoid.ofList (padWord w)) ∈ Fr ↔ w ∈ L
      rw [(hpadWord_eval w).2]
      simp only [Fr, Set.mem_image, WithOne.coe_inj]
      constructor
      · rintro ⟨t, ⟨_, _, htFL⟩, hEq⟩
        have hval : t.val = η.evalList w := congrArg SandwichTriple.val hEq
        exact (hFL_iff w).mp (hval ▸ htFL)
      · intro hwL
        exact ⟨_, ⟨rfl, hwr, (hFL_iff w).mpr hwL⟩, rfl⟩
    let prePad : _root_.Language Δ → _root_.Language α := fun K ↦
      {w : List α | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ padWord w ∈ K}
    have hind : ∀ {K : _root_.Language Δ}, DelayWreathBounded Δ V d K →
        ModWreathLang α V (prePad K) := by
      intro K hK
      induction hK with
      | @of_last_letters k hkd Sk =>
        have hlast_eq : ∀ w : List α,
            (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r →
              lastLetters k (padWord w) = ⟨List.replicate k (Sum.inr r), by simp⟩ := by
          intro w hwr
          obtain ⟨pref, hpref⟩ := (hpadWord_eval w).1
          rw [hwr] at hpref
          apply Subtype.ext
          dsimp only [val_lastLetters]
          rw [hpref]
          have hrep_split : List.replicate d (Sum.inr r : Δ) =
              List.replicate (d - k) (Sum.inr r : Δ) ++ List.replicate k (Sum.inr r : Δ) := by
            rw [← List.replicate_add, Nat.sub_add_cancel hkd]
          rw [hrep_split, ← List.append_assoc]
          have hlen_sub : (pref ++ List.replicate (d - k) (Sum.inr r) ++
              List.replicate k (Sum.inr r)).length - k =
              (pref ++ List.replicate (d - k) (Sum.inr r)).length := by
            simp; omega
          rw [hlen_sub, List.drop_left]
        by_cases hmemS : (⟨List.replicate k (Sum.inr r), by simp⟩ : BoundedWord Δ k) ∈ Sk
        · have hEq : prePad {w | lastLetters k w ∈ Sk} =
              ({w : List α |
                (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ ({r} : Set (Fin s))} :
                _root_.Language α) := by
            refine Set.ext fun w ↦ ?_
            change ((⟨w.length % s, _⟩ : Fin s) = r ∧ lastLetters k (padWord w) ∈ Sk) ↔
              (⟨w.length % s, _⟩ : Fin s) = r
            exact ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, by rw [hlast_eq w hr]; exact hmemS⟩⟩
          rw [hEq]
          exact ModWreathLang.of_length_mod hs {r}
        · have hEq : prePad {w | lastLetters k w ∈ Sk} =
              ({w : List α |
                (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ (∅ : Set (Fin s))} :
                _root_.Language α) := by
            refine Set.ext fun w ↦ ?_
            change ((⟨w.length % s, _⟩ : Fin s) = r ∧ lastLetters k (padWord w) ∈ Sk) ↔ False
            exact ⟨fun ⟨hr, hS⟩ ↦ hmemS (by rwa [← hlast_eq w hr]), False.elim⟩
          rw [hEq]
          exact ModWreathLang.of_length_mod hs ∅
      | @of_tagged k hkd L' hreg' hV' =>
        let N := L'.SyntacticMonoid
        have _ : Finite N := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg'
        let fN : FreeMonoid (Δ × BoundedWord Δ k) →* N := L'.homSyntacticMonoid
        let FN : Set N := (fN ∘ FreeMonoid.ofList) '' L'
        have hrecN_iff : ∀ z : List (Δ × BoundedWord Δ k),
            z ∈ L' ↔ fN (FreeMonoid.ofList z) ∈ FN := fun z ↦ by
          constructor
          · exact fun hz ↦ ⟨z, hz, rfl⟩
          · rintro ⟨y, hy, heq⟩
            have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
            simp only [List.nil_append, List.append_nil] at hmy
            exact hmy.mp hy
        let localTagged : α × Fin s → List (Δ × BoundedWord Δ k) := fun ap ↦
          (tagPrev k (List.replicate d (Sum.inr ap.2) ++ blockΔ ap)).drop d
        have htagPrev_pad : ∀ w : List α,
            tagPrev k (padWord w) =
              tagPrev k (List.replicate d (Sum.inr ⟨0, hs⟩)) ++
                (tagMod s hs w).flatMap localTagged := by
          intro w
          induction w using List.reverseRecOn with
          | nil => simp [padWord]
          | append_singleton w a ih =>
            have hpad_app : padWord (w ++ [a]) =
                padWord w ++ blockΔ (a, ⟨w.length % s, Nat.mod_lt _ hs⟩) := by
              simp [padWord, tagMod_append_singleton, List.flatMap_append, List.append_assoc]
            obtain ⟨pref, hpref⟩ := (hpadWord_eval w).1
            rw [hpad_app]
            have hstep : tagPrev k (padWord w ++ blockΔ (a, ⟨w.length % s, Nat.mod_lt _ hs⟩)) =
                tagPrev k (padWord w) ++
                  localTagged (a, ⟨w.length % s, Nat.mod_lt _ hs⟩) := by
              conv_lhs => rw [hpref]
              rw [tagPrev_append_of_replicate hkd pref (Sum.inr ⟨w.length % s, Nat.mod_lt _ hs⟩)
                (blockΔ (a, ⟨w.length % s, Nat.mod_lt _ hs⟩)), ← hpref]
            rw [hstep, ih, tagMod_append_singleton, List.flatMap_append, List.flatMap_singleton,
              List.append_assoc]
        let n_init : N := fN (FreeMonoid.ofList (tagPrev k (List.replicate d (Sum.inr ⟨0, hs⟩))))
        let gN : FreeMonoid (α × Fin s) →* N :=
          FreeMonoid.lift fun ap ↦ fN (FreeMonoid.ofList (localTagged ap))
        have hgN_ofList : ∀ z : List (α × Fin s),
            gN (FreeMonoid.ofList z) = fN (FreeMonoid.ofList (z.flatMap localTagged)) := by
          intro z
          induction z with
          | nil => simp
          | cons ap z ih =>
            have h1 : FreeMonoid.ofList (ap :: z) = FreeMonoid.of ap * FreeMonoid.ofList z := rfl
            rw [h1, map_mul, FreeMonoid.lift_eval_of, ih, List.flatMap_cons,
              FreeMonoid.ofList_append, map_mul]
        let L_mod : _root_.Language (α × Fin s) :=
          (gN ∘ FreeMonoid.ofList) ⁻¹' {n : N | n_init * n ∈ FN}
        have hL_mod_reg : L_mod.IsRegular := _root_.Language.IsRegular.of_finite_monoid gN _
        have hL_mod_V : V.Contains L_mod.SyntacticMonoid :=
          V.contains_of_divides hV'
            (PaperLib.Language.syntacticMonoid_divides_of_recognizes gN _ rfl)
        have hEq : prePad {w | tagPrev k w ∈ L'} =
            (({w : List α |
              (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ ({r} : Set (Fin s))} :
              _root_.Language α) ⊓
              ({w : List α | tagMod s hs w ∈ L_mod} : _root_.Language α)) := by
          refine Set.ext fun w ↦ ?_
          change ((⟨w.length % s, _⟩ : Fin s) = r ∧ tagPrev k (padWord w) ∈ L') ↔
            (⟨w.length % s, _⟩ : Fin s) = r ∧ gN (FreeMonoid.ofList (tagMod s hs w)) ∈
              {n : N | n_init * n ∈ FN}
          rw [hrecN_iff, htagPrev_pad w, FreeMonoid.ofList_append, map_mul, hgN_ofList]
          rfl
        rw [hEq]
        exact ModWreathLang.inter (ModWreathLang.of_length_mod hs {r})
          (ModWreathLang.of_tagged hs hL_mod_reg hL_mod_V)
      | @union K₁ K₂ _ _ ih₁ ih₂ =>
        have hEq : prePad (K₁ + K₂) = prePad K₁ + prePad K₂ := by
          refine Set.ext fun w ↦ ?_
          exact Iff.trans (and_congr_right fun _ ↦ _root_.Language.mem_add K₁ K₂ (padWord w))
            (Iff.trans and_or_left (_root_.Language.mem_add (prePad K₁) (prePad K₂) w).symm)
        rw [hEq]
        exact ModWreathLang.union ih₁ ih₂
      | @inter K₁ K₂ _ _ ih₁ ih₂ =>
        have hEq : prePad (K₁ ⊓ K₂) = prePad K₁ ⊓ prePad K₂ := by
          refine Set.ext fun _ ↦
            ⟨fun ⟨hr, h₁, h₂⟩ ↦ ⟨⟨hr, h₁⟩, ⟨hr, h₂⟩⟩, fun ⟨⟨hr, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hr, h₁, h₂⟩⟩
        rw [hEq]
        exact ModWreathLang.inter ih₁ ih₂
    have hK_mod := hind hKr_bdd
    have hEq_r : ({w : List α | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ w ∈ L} :
        _root_.Language α) = prePad Kr := by
      refine Set.ext fun w ↦ ?_
      exact and_congr_right fun hr ↦ (hpadWord_iff w hr).symm
    rwa [hEq_r]
  have hzero_mod : ModWreathLang α V (0 : _root_.Language α) := by
    have hEq : (0 : _root_.Language α) =
        {w : List α | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ (∅ : Set (Fin s))} := rfl
    rw [hEq]
    exact ModWreathLang.of_length_mod hs ∅
  have hL_union : L = Finset.univ.sup fun r : Fin s ↦
      ({w : List α | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ w ∈ L} :
        _root_.Language α) := by
    refine Set.ext fun w ↦ ?_
    rw [Finset.sup_univ_eq_iSup]
    have hiSup : (w ∈ (⨆ r : Fin s,
        ({w : List α | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ w ∈ L} :
          _root_.Language α))) ↔
        ∃ r : Fin s, (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ w ∈ L := Set.mem_iUnion
    refine Iff.trans ?_ hiSup.symm
    exact ⟨fun hw ↦ ⟨⟨w.length % s, Nat.mod_lt _ hs⟩, rfl, hw⟩, fun ⟨_, _, hw⟩ ↦ hw⟩
  rw [hL_union]
  refine Finset.univ.induction_on hzero_mod fun r _ _ ih ↦ ?_
  rw [Finset.sup_insert]
  exact ModWreathLang.union (hslice_r r) ih

/-- **Dartois–Paperman theorem** (Dartois–Paperman, 2014; Section 3.1, p. 7): for every local
variety of finite monoids `V` and every finite non-empty alphabet `α`, `L(QV) = L(V * Mod)`. -/
theorem quasiLang_eq_modWreathLang_of_isLocal {V : MonoidVariety} (hloc : IsLocal V)
    (α : Type) [Finite α] [Nonempty α] :
    QuasiLang α V = {L | ModWreathLang α V L} :=
  Set.Subset.antisymm (quasiLang_subset_modWreathLang_of_isLocal hloc α)
    fun _ h ↦ (modWreathLang_subset_prog_and_quasi h).2.2

/-- **Proposition 3.4 (`\label{prop-local}`,
`\label{ptn:Regular_languages_local_sp-variety_of_finite_monoids}`)**: for every local `sp`-variety
of finite monoids `V` and every finite non-empty alphabet `α`, `P(V) ∩ Reg = L(QV)`. -/
theorem prog_inter_reg_eq_quasi_of_isLocal_isSpVariety {V : MonoidVariety} (hloc : IsLocal V)
    (hsp : IsSpVariety V) (α : Type) [Finite α] [Nonempty α] :
    ProgVariety α V ∩ {L | L.IsRegular} = QuasiLang α V := by
  apply Set.Subset.antisymm
  · exact prog_inter_reg_subset_quasi_of_isSpVariety hsp (ne_trivial_of_isLocal hloc) α
  · intro L hL
    have hmod : ModWreathLang α V L := quasiLang_subset_modWreathLang_of_isLocal hloc α hL
    have hboth := modWreathLang_subset_prog_and_quasi hmod
    exact ⟨hboth.1, hboth.2.1⟩

end Papers.arxiv_2101_07495
