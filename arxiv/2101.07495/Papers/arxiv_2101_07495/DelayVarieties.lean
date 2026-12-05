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

public import Papers.arxiv_2101_07495.SemigroupProgClosure

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Semigroup `p`-Varieties `V * D` and Proposition 3.1 (`arXiv:2101.07495`, Section 3.1)

Under standard Lean axioms, this module formalizes Proposition 3.1 (`\label{prop-pv}`,
Péladeau–Straubing–Thérien, 1997):

* **Proposition 3.1 (`\label{prop-pv}`)**: `prop_pv`, proving that whenever `V * D`
  (`delaySemigroupVariety V`) is a `p`-variety of semigroups, for every finite non-empty alphabet
  `α`, `ProgSemigroupVariety α (delaySemigroupVariety V) ∩ {L | L.IsRegular} =
  {L | ModSemigroupWreathLang α (delaySemigroupVariety V) L}`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-! ### 3. Block Extraction and Proposition 3.1 (`\label{prop-pv}`) -/

private def blockFlatten {α : Type*} {s : ℕ} (W : List (BlockAlphabet α s)) : List α :=
  (W.map Subtype.val).flatten

private lemma blockFlatten_nil {α : Type*} {s : ℕ} :
    blockFlatten ([] : List (BlockAlphabet α s)) = [] := rfl

private lemma blockFlatten_cons {α : Type*} {s : ℕ}
    (u : BlockAlphabet α s) (U : List (BlockAlphabet α s)) :
    blockFlatten (u :: U) = u.1 ++ blockFlatten U := rfl

private def toBlocks {α : Type*} (s : ℕ) (hs : 0 < s) (w : List α) : List (BlockAlphabet α s) :=
  List.ofFn fun q : Fin (w.length / s) ↦
    ⟨(w.drop (q.val * s)).take s, by
      have hq : (q.val + 1) * s ≤ w.length :=
        (Nat.le_div_iff_mul_le hs).mp (Nat.succ_le_of_lt q.isLt)
      rw [List.length_take, List.length_drop, Nat.succ_mul] at *
      omega⟩

private lemma length_toBlocks {α : Type*} (s : ℕ) (hs : 0 < s) (w : List α) :
    (toBlocks s hs w).length = w.length / s :=
  List.length_ofFn

private lemma getElem_toBlocks_val {α : Type*} (s : ℕ) (hs : 0 < s) (w : List α)
    (j : ℕ) (hj : j < (toBlocks s hs w).length) :
    ((toBlocks s hs w)[j]'hj).1 = (w.drop (j * s)).take s :=
  congrArg Subtype.val (List.getElem_ofFn hj)

private lemma blockFlatten_toBlocks {α : Type*} (s : ℕ) (hs : 0 < s) (w : List α) :
    blockFlatten (toBlocks s hs w) = w.take ((w.length / s) * s) := by
  have h1 : ∀ (k : ℕ), k ≤ w.length / s →
      ((List.ofFn fun q : Fin k ↦ (w.drop (q.val * s)).take s).flatten) = w.take (k * s) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk), Nat.succ_mul, List.take_add]
  have h2 : ∀ (W : List (BlockAlphabet α s)),
      blockFlatten W = (List.ofFn fun j : Fin W.length ↦ (W[j.val]'j.isLt).1).flatten := by
    intro W; induction W with
    | nil => rfl
    | cons u W ih =>
      rw [blockFlatten_cons, ih, List.ofFn_succ, List.flatten_cons]
      rfl
  rw [h2 (toBlocks s hs w)]
  have hEq : (List.ofFn fun j : Fin (toBlocks s hs w).length ↦
      ((toBlocks s hs w)[j.val]'j.isLt).1) =
      List.ofFn fun q : Fin (w.length / s) ↦ (w.drop (q.val * s)).take s := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_ofFn, length_toBlocks]
    · intro j hj₁ hj₂
      rw [List.getElem_ofFn, List.getElem_ofFn, getElem_toBlocks_val]
  rw [hEq]
  exact h1 (w.length / s) le_rfl

private lemma lastLetters_toBlocks {α : Type*} (s : ℕ) (hs : 0 < s) {r : Fin s} (k : ℕ)
    {w : List α} (hwr : w.length % s = r.val) :
    lastLetters k (toBlocks s hs w) =
      ⟨toBlocks s hs (lastLetters (k * s + r.val) w).1, by
        rw [length_toBlocks]
        have hlen := (lastLetters (k * s + r.val) w).2
        have h1 : (lastLetters (k * s + r.val) w).1.length ≤ k * s + (s - 1) := by
          have := r.isLt; omega
        have h2 : (k * s + (s - 1)) / s = k := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (by omega),
            Nat.zero_add]
        exact (Nat.div_le_div_right h1).trans (le_of_eq h2)⟩ := by
  apply Subtype.ext
  dsimp only [val_lastLetters]
  let q := w.length / s
  have hw_len : w.length = q * s + r.val := by
    have := Nat.div_add_mod w.length s
    rw [hwr, Nat.mul_comm] at this
    exact this.symm
  have hsub : w.length - (k * s + r.val) = (q - k) * s := by
    rw [hw_len, Nat.add_sub_add_right, ← Nat.sub_mul]
  have hrem_div : (w.drop (w.length - (k * s + r.val))).length / s = q - (q - k) := by
    rw [List.length_drop, hsub, hw_len]
    have h1 : q * s + r.val - (q - k) * s = (q - (q - k)) * s + r.val := by
      have hle : (q - k) * s ≤ q * s := Nat.mul_le_mul_right s (Nat.sub_le q k)
      rw [Nat.add_comm (q * s) r.val, Nat.add_sub_assoc hle, ← Nat.sub_mul, Nat.add_comm]
    rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  apply List.ext_getElem
  · rw [List.length_drop, length_toBlocks, length_toBlocks, hrem_div]
  · intro j hj₁ hj₂
    apply Subtype.ext
    rw [List.getElem_drop, getElem_toBlocks_val, getElem_toBlocks_val, length_toBlocks,
      List.drop_drop, hsub, show (q - k) * s + j * s = ((q - k) + j) * s by rw [Nat.add_mul]]

private lemma modSemigroupWreath_of_delayWreath {V : MonoidVariety} {α : Type}
    [Finite α] [Nonempty α] {K : _root_.Language α} (hK : DelayWreathLang α V K) :
    ModSemigroupWreathLang α (delaySemigroupVariety V) K := by
  let g : α × Fin 1 → List α := fun p ↦ [p.1]
  have hK1 : DelayWreathLang (α × Fin 1) V {z | z.flatMap g ∈ K} :=
    delayWreathLang_preimage_nonempty_hom (fun _ ↦ List.cons_ne_nil _ _) hK
  have hK1_reg : _root_.Language.IsRegular {z : List (α × Fin 1) | z.flatMap g ∈ K} :=
    delayWreathLang_isRegular hK1
  have hK1_W := delaySemigroupVariety_contains_of_delayWreath hK1
  have hflat_ofFn : ∀ (m : ℕ) (f : Fin m → α × Fin 1),
      (List.ofFn f).flatMap (fun p ↦ [p.1]) = List.ofFn (fun j ↦ (f j).1) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro f; simp [List.ofFn_succ, ih]
  have hEq : K = {w : List α | tagMod 1 Nat.one_pos w ∈ {z | z.flatMap g ∈ K}} := by
    ext w
    change w ∈ K ↔ (tagMod 1 Nat.one_pos w).flatMap g ∈ K
    have hid : (tagMod 1 Nat.one_pos w).flatMap g = w := by
      have hfg : ∀ l : List (α × Fin 1), l.flatMap g = l.map Prod.fst := fun l ↦ by
        induction l with
        | nil => rfl
        | cons p l ih => simp [g, ih]
      rw [hfg, map_fst_tagMod]
    rw [hid]
  rw [hEq]
  exact .of_tagged Nat.one_pos hK1_reg hK1_W

private lemma modSemigroupWreath_zero {W : SemigroupVariety} (α : Type) :
    ModSemigroupWreathLang α W (0 : _root_.Language α) := by
  have hEq : (0 : _root_.Language α) =
      {w | (⟨w.length % 1, Nat.mod_lt _ Nat.one_pos⟩ : Fin 1) ∈ (∅ : Set (Fin 1))} := rfl
  rw [hEq]
  exact .of_length_mod Nat.one_pos ∅

private lemma modSemigroupWreath_iSup {W : SemigroupVariety} {α ι : Type} [Finite ι]
    {K : ι → _root_.Language α} (hK : ∀ i, ModSemigroupWreathLang α W (K i)) :
    ModSemigroupWreathLang α W (⨆ i, K i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.univ.induction_on (modSemigroupWreath_zero α) fun i _ _ ih ↦ ?_
  rw [Finset.sup_insert]
  exact .union (hK i) ih

@[ext]
private structure ModTagMon (k : ℕ) (M' : Type*) where
  fn : Fin k → M'
  shift : ZMod k

private instance instFiniteModTagMon (k : ℕ) [NeZero k] (M' : Type*) [Finite M'] :
    Finite (ModTagMon k M') :=
  Finite.of_injective (fun x : ModTagMon k M' ↦ (x.fn, x.shift)) fun _ _ h ↦
    ModTagMon.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private instance instMonoidModTagMon (k : ℕ) [NeZero k] (M' : Type*) [Monoid M'] :
    Monoid (ModTagMon k M') where
  one := { fn := fun _ ↦ 1, shift := 0 }
  mul p₁ p₂ :=
    { fn := fun r ↦ p₁.fn r * p₂.fn ⟨(r.val + p₁.shift.val) % k, Nat.mod_lt _ (NeZero.pos k)⟩
      shift := p₁.shift + p₂.shift }
  one_mul a := by
    refine ModTagMon.ext (funext fun r ↦ ?_) (zero_add _)
    change (1 : M') * a.fn ⟨(r.val + (0 : ZMod k).val) % k, _⟩ = a.fn r
    rw [one_mul]
    congr 1
    ext
    dsimp
    rw [ZMod.val_zero, Nat.add_zero, Nat.mod_eq_of_lt r.isLt]
  mul_one a := ModTagMon.ext (funext fun _ ↦ mul_one _) (add_zero _)
  mul_assoc a b c := by
    refine ModTagMon.ext (funext fun r ↦ ?_) (add_assoc _ _ _)
    change (a.fn r * b.fn _) * c.fn ⟨(r.val + (a.shift + b.shift).val) % k, _⟩ =
      a.fn r * (b.fn _ * c.fn ⟨(((r.val + a.shift.val) % k) + b.shift.val) % k, _⟩)
    rw [mul_assoc]
    congr 1
    congr 1
    apply congrArg c.fn
    ext
    dsimp
    rw [ZMod.val_add, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- **Proposition 3.1 (`\label{prop-pv}`, Péladeau–Straubing–Thérien, 1997, Section 3.1, p. 6)**:
let `V` be a variety of finite monoids such that `delaySemigroupVariety V` (`V * D`) is a
`p`-variety of semigroups (`IsPSemigroupVariety`). Then for every finite non-empty alphabet `α`,
`ProgSemigroupVariety α (delaySemigroupVariety V) ∩ {L | L.IsRegular} =
{L | ModSemigroupWreathLang α (delaySemigroupVariety V) L}`. -/
theorem prop_pv {V : MonoidVariety} (hW : IsPSemigroupVariety (delaySemigroupVariety V))
    (α : Type) [Finite α] [Nonempty α] :
    ProgSemigroupVariety α (delaySemigroupVariety V) ∩ {L | L.IsRegular} =
      {L | ModSemigroupWreathLang α (delaySemigroupVariety V) L} := by
  classical
  let W := delaySemigroupVariety V
  have hV_ne : V ≠ MonoidVariety.trivial := ne_trivial_of_isPSemigroupVariety_delay hW
  have hcl := progSemigroup_closure hV_ne
  apply Set.Subset.antisymm
  · -- Inclusion 1 (`⊆`): `P(V * D) ∩ Reg ⊆ L(V * D * Mod)`
    rintro L ⟨hprog, hreg⟩
    have _ : Finite L.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
    let η := syntacticStamp L
    let s := η.stabilityIndex
    have hs : 0 < s := η.stabilityIndex_pos
    let S₀ := η.stableSubsemigroup
    have hsing_prog : ∀ q : L.SyntacticMonoid,
        ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {q} : _root_.Language α) ∈
          ProgSemigroupVariety α W := fun q ↦ by
      have hsurjL : Function.Surjective (L.homSyntacticMonoid ∘ FreeMonoid.ofList) := fun m ↦ by
        obtain ⟨x, rfl⟩ := Con.mk'_surjective m
        exact ⟨x.toList, by simp [FreeMonoid.ofList_toList]⟩
      obtain ⟨w₀, rfl⟩ := hsurjL q
      change ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
        {L.homSyntacticMonoid (FreeMonoid.ofList w₀)} : _root_.Language α) ∈
          ProgSemigroupVariety α W
      let repL : L.SyntacticMonoid → List α := fun m ↦ Classical.choose (hsurjL m)
      have hrepL : ∀ m, L.homSyntacticMonoid (FreeMonoid.ofList (repL m)) = m := fun m ↦
        Classical.choose_spec (hsurjL m)
      rw [PaperLib.Language.preimage_homSyntacticMonoid_singleton_eq L w₀ repL hrepL]
      have htop : (⊤ : _root_.Language α) ∈ ProgSemigroupVariety α W := by
        have hEq : (0 : _root_.Language α)ᶜ = ⊤ :=
          Set.ext fun x ↦ iff_of_true (_root_.Language.notMem_zero x) trivial
        exact hEq ▸ hcl.2.1 α (hcl.1 α)
      let _ : Fintype (L.SyntacticMonoid × L.SyntacticMonoid) := Fintype.ofFinite _
      rw [← Finset.inf_univ_eq_iInf]
      refine Finset.univ.induction_on htop fun p _ _ ih ↦ ?_
      rw [Finset.inf_insert]
      refine hcl.2.2.2.1 α ?_ ih
      split_ifs
      · exact hcl.2.2.2.2.1 α _ _ hprog
      · exact hcl.2.1 α (hcl.2.2.2.2.1 α _ _ hprog)
    have hWS₀ : W.Contains S₀ := by
      apply hW S₀
      rintro K ⟨F, rfl⟩
      let K_S₀ : _root_.Language S₀ :=
        {w | w ≠ [] ∧ SemigroupWithOne.evalMorph S₀ (FreeMonoid.ofList w) ∈
          SemigroupWithOne.coeHom S₀ '' F}
      change K_S₀ ∈ ProgSemigroupVariety S₀ W
      have hmem_S₀ : ∀ m : S₀, m.1 ∈ η.imageLength s :=
        fun m ↦ (η.mem_stableSubsemigroup_iff m.1).mp m.2
      let rep : S₀ → List α := fun m ↦ Classical.choose (hmem_S₀ m)
      have hrep_len : ∀ m : S₀, (rep m).length = s :=
        fun m ↦ (Classical.choose_spec (hmem_S₀ m)).1
      have hrep_val : ∀ m : S₀, η.evalList (rep m) = m.1 :=
        fun m ↦ (Classical.choose_spec (hmem_S₀ m)).2
      let μ_rep : _root_.Language.Hom S₀ α :=
        { toFun := fun w ↦ w.flatMap rep
          map_nil' := rfl
          map_append' := fun _ _ ↦ List.flatMap_append }
      have hμ_lm : ∀ m : S₀, (μ_rep [m]).length = s := fun m ↦ by
        change (rep m ++ []).length = s; simp [hrep_len m]
      let Ftype := {m : S₀ // m ∈ F}
      let _ : Fintype Ftype := Fintype.ofFinite Ftype
      let pieceF (m : Ftype) : _root_.Language S₀ :=
        (((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {m.1.1} :
          _root_.Language α).preimage μ_rep)
      have hiSup_prog : ∀ u : Finset Ftype, u.sup pieceF ∈ ProgSemigroupVariety S₀ W := by
        intro u; induction u using Finset.induction_on with
        | empty => exact hcl.1 S₀
        | @insert m u _ ih =>
          rw [Finset.sup_insert]
          exact hcl.2.2.1 S₀ (hcl.2.2.2.2.2 S₀ α hs hμ_lm (hsing_prog m.1.1)) ih
      have huniv_prog := hiSup_prog Finset.univ
      rcases huniv_prog with ⟨T, iST, iNT, iFT, hWT, bnd, hbnd, hPT⟩
      refine ⟨T, iST, iNT, iFT, hWT, bnd, hbnd, fun n hn ↦ ?_⟩
      obtain ⟨P, FT, hPFT, hlenT⟩ := hPT n hn
      refine ⟨P, FT, fun x ↦ ?_, hlenT⟩
      have heval_x : ∀ {w : List S₀} (hw : w ≠ []),
          ∃ m : S₀, SemigroupWithOne.evalMorph S₀ (FreeMonoid.ofList w) =
            SemigroupWithOne.coeHom S₀ m ∧ η.evalList (μ_rep w) = m.1 := by
        intro w; induction w with
        | nil => intro h; exact absurd rfl h
        | cons m₀ rest ih =>
          intro _
          rcases rest with _ | ⟨m₁, rest'⟩
          · refine ⟨m₀, SemigroupWithOne.evalMorph_of m₀, ?_⟩
            change η.evalList (rep m₀ ++ []) = m₀.1
            simp [hrep_val m₀]
          · obtain ⟨m', hm'1, hm'2⟩ := ih (List.cons_ne_nil m₁ rest')
            refine ⟨m₀ * m', ?_, ?_⟩
            · have h1 : FreeMonoid.ofList (m₀ :: m₁ :: rest') =
                  FreeMonoid.of m₀ * FreeMonoid.ofList (m₁ :: rest') := rfl
              rw [h1, map_mul, SemigroupWithOne.evalMorph_of, hm'1, ← map_mul]
            · change η.evalList (rep m₀ ++ μ_rep (m₁ :: rest')) = m₀.1 * m'.1
              rw [Stamp.evalList_append, hrep_val m₀, hm'2]
      have hne_x : List.ofFn x ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_ofFn, List.length_nil] at this; omega
      obtain ⟨mx, hmx1, hmx2⟩ := heval_x hne_x
      let U_S₀ : _root_.Language S₀ := Finset.univ.sup pieceF
      have hPFT_x : U_S₀.slice n x = true ↔ P.eval x ∈ FT := hPFT x
      have hU_eq : U_S₀ = ⨆ m : Ftype, pieceF m := Finset.sup_univ_eq_iSup pieceF
      rw [← hPFT_x, Language.slice_eq_true_iff, Language.slice_eq_true_iff, hU_eq, mem_iSup_lang]
      refine ⟨fun ⟨_, hmemF⟩ ↦ ?_, fun ⟨⟨m, hmF⟩, hm_eq⟩ ↦ ⟨hne_x, ?_⟩⟩
      · rw [hmx1] at hmemF
        obtain ⟨m₀, hm₀F, hm₀_eq⟩ := hmemF
        have hmx_eq : m₀ = mx := SemigroupWithOne.coeHom_injective hm₀_eq
        exact ⟨⟨mx, hmx_eq ▸ hm₀F⟩, hmx2⟩
      · have hm_eq' : η.evalList (μ_rep (List.ofFn x)) = m.1 := hm_eq
        have heq_m : mx = m := Subtype.ext (hmx2.symm.trans hm_eq')
        rw [hmx1]
        exact ⟨mx, heq_m.symm ▸ hmF, rfl⟩
    let B := BlockAlphabet α s
    let FL : Set L.SyntacticMonoid := (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L
    have hFL_iff : ∀ w : List α, η.evalList w ∈ FL ↔ w ∈ L := fun w ↦ by
      refine ⟨?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
      rintro ⟨y, hy, heq⟩
      have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
      simp only [List.nil_append, List.append_nil] at hmy
      exact hmy.mp hy
    have hshort : ModSemigroupWreathLang α W {w : List α | w.length < s ∧ w ∈ L} := by
      let ShortT := {b : BoundedWord α s // b.1.length < s ∧ b.1 ∈ L}
      have hEq : ({w : List α | w.length < s ∧ w ∈ L} : _root_.Language α) =
          ⨆ u : ShortT, ({u.1.1} : _root_.Language α) := by
        ext w
        change (w.length < s ∧ w ∈ L) ↔ w ∈ ⋃ u : ShortT, ({u.1.1} : Set (List α))
        rw [Set.mem_iUnion]
        exact ⟨fun ⟨hlt, hw⟩ ↦ ⟨⟨⟨w, Nat.le_of_lt hlt⟩, hlt, hw⟩, rfl⟩,
          fun ⟨⟨_, hlt, hw⟩, hEq⟩ ↦ hEq ▸ ⟨hlt, hw⟩⟩
      rw [hEq]
      exact modSemigroupWreath_iSup fun u ↦
        modSemigroupWreath_of_delayWreath (delayWreathLang_singleton V u.1.1)
    have hpull_blocks : ∀ (r : Fin s) {KB : _root_.Language B},
        DelayWreathLang B V KB →
          ModSemigroupWreathLang α W
            {w : List α | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧
              toBlocks s hs w ∈ KB} := by
      intro r KB hKB
      induction hKB with
      | of_last_letters k SB =>
        let Sα : Set (BoundedWord α (k * s + r.val)) :=
          {u | ⟨toBlocks s hs u.1, by
            rw [length_toBlocks]
            have h1 : u.1.length ≤ k * s + (s - 1) := by have := u.2; have := r.isLt; omega
            have h2 : (k * s + (s - 1)) / s = k := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (by omega),
                Nat.zero_add]
            exact (Nat.div_le_div_right h1).trans (le_of_eq h2)⟩ ∈ SB}
        let L_lhs : _root_.Language α :=
          {w | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧
            toBlocks s hs w ∈ ({W₀ | lastLetters k W₀ ∈ SB} : _root_.Language B)}
        have hEq : L_lhs =
            ({w | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ ({r} : Set (Fin s))} :
              _root_.Language α) ⊓
              {w | lastLetters (k * s + r.val) w ∈ Sα} := by
          ext w
          refine and_congr_right fun hr ↦ ?_
          have hwr : w.length % s = r.val := congrArg Fin.val hr
          change lastLetters k (toBlocks s hs w) ∈ SB ↔ _
          rw [lastLetters_toBlocks s hs k hwr]
          rfl
        change ModSemigroupWreathLang α W L_lhs
        rw [hEq]
        exact .inter (.of_length_mod hs {r})
          (modSemigroupWreath_of_delayWreath (.of_last_letters (k * s + r.val) Sα))
      | @of_tagged k L'B hregB hVB =>
        let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
        let N := L'B.SyntacticMonoid
        have _ : Finite N := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L'B).mp hregB
        let fN := L'B.homSyntacticMonoid
        let FN : Set N := (fN ∘ FreeMonoid.ofList) '' L'B
        have hrecNB : ∀ Z, Z ∈ L'B ↔ fN (FreeMonoid.ofList Z) ∈ FN := fun Z ↦ by
          refine ⟨fun hZ ↦ ⟨Z, hZ, rfl⟩, ?_⟩
          rintro ⟨Y, hY, heq⟩
          have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
          simp only [List.nil_append, List.append_nil] at hmy
          exact hmy.mp hY
        let D := (k + 1) * s - 1
        let stepZ : ((α × Fin s) × BoundedWord (α × Fin s) D) → N := fun xp ↦
          if xp.1.2.val = s - 1 then
            let raw : List α := xp.2.1.map Prod.fst ++ [xp.1.1]
            let blks := toBlocks s hs raw
            if hne : blks ≠ [] then
              if hdl : blks.dropLast.length ≤ k then
                fN (FreeMonoid.of (blks.getLast hne, ⟨blks.dropLast, hdl⟩))
              else 1
            else 1
          else 1
        let gZ : FreeMonoid ((α × Fin s) × BoundedWord (α × Fin s) D) →* N :=
          FreeMonoid.lift stepZ
        let L'Z : _root_.Language ((α × Fin s) × BoundedWord (α × Fin s) D) :=
          (gZ ∘ FreeMonoid.ofList) ⁻¹' FN
        have hLZ_reg : L'Z.IsRegular := _root_.Language.IsRegular.of_finite_monoid gZ FN
        have hLZ_V : V.Contains L'Z.SyntacticMonoid :=
          V.contains_of_divides hVB
            (PaperLib.Language.syntacticMonoid_divides_of_recognizes gZ FN rfl)
        let KZ : _root_.Language (α × Fin s) := {z | tagPrev D z ∈ L'Z}
        have hKZ_delay : DelayWreathLang (α × Fin s) V KZ := .of_tagged D hLZ_reg hLZ_V
        have hKZ_reg : KZ.IsRegular := delayWreathLang_isRegular hKZ_delay
        have hKZ_W : W.Contains (SyntacticSemigroup KZ) :=
          delaySemigroupVariety_contains_of_delayWreath hKZ_delay
        have hgZ_eval : ∀ (w : List α), w.length % s = r.val →
            gZ (FreeMonoid.ofList (tagPrev D (tagMod s hs w))) =
              fN (FreeMonoid.ofList (tagPrev k (toBlocks s hs w))) := by
          intro w hwr
          let z := tagMod s hs w
          let Wb := toBlocks s hs w
          have hz_len : z.length = w.length := length_tagMod s hs w
          have hWb_len : Wb.length = w.length / s := length_toBlocks s hs w
          have hw_decomp : w.length = Wb.length * s + r.val := by
            rw [hWb_len]
            have := Nat.div_add_mod w.length s
            rw [hwr, Nat.mul_comm] at this
            exact this.symm
          have hz_fst : z.map Prod.fst = w := map_fst_tagMod s hs w
          have hitem : ∀ (i : ℕ) (hi : i < w.length),
              stepZ ((tagPrev D z)[i]'(by rw [length_tagPrev, hz_len]; exact hi)) =
                if hmod : i % s = s - 1 then
                  let t := i / s
                  have ht : t < Wb.length := by
                    by_contra hnot
                    have hle_mul : Wb.length * s ≤ t * s :=
                      Nat.mul_le_mul_right s (Nat.not_lt.mp hnot)
                    have hi_eq : i = t * s + (s - 1) := by
                      have := Nat.div_add_mod i s; rw [hmod, Nat.mul_comm] at this; exact this.symm
                    have hr_lt := r.isLt
                    omega
                  fN (FreeMonoid.of (Wb[t]'ht,
                    ⟨(Wb.take t).drop (t - k), by
                      rw [List.length_drop, List.length_take]; omega⟩))
                else 1 := by
            intro i hi
            have hget : (tagPrev D z)[i]'(by rw [length_tagPrev, hz_len]; exact hi) =
                ((w[i]'hi, ⟨i % s, Nat.mod_lt _ hs⟩),
                  ⟨(z.take i).drop (i - D), by
                    rw [List.length_drop, List.length_take]; omega⟩) := by
              rw [getElem_tagPrev]
              refine Prod.ext ?_ rfl
              dsimp only [z]
              exact getElem_tagMod s hs w i (by rw [length_tagMod]; exact hi)
            rw [hget]
            dsimp only [stepZ]
            by_cases hmod : i % s = s - 1
            · simp only [hmod, ↓reduceIte, ↓reduceDIte]
              let t := i / s
              have hi_eq : i = t * s + (s - 1) := by
                have := Nat.div_add_mod i s; rw [hmod, Nat.mul_comm] at this; exact this.symm
              have ht_lt : t < Wb.length := by
                by_contra hnot
                have hle_mul : Wb.length * s ≤ t * s :=
                  Nat.mul_le_mul_right s (Nat.not_lt.mp hnot)
                have hr_lt := r.isLt
                omega
              have hiD : i - D = (t - k) * s := by
                have hD_eq : D = k * s + (s - 1) := by
                  dsimp [D]; rw [Nat.succ_mul]; omega
                rw [hi_eq, hD_eq, Nat.add_sub_add_right, ← Nat.sub_mul]
              have hraw : ((z.take i).drop (i - D)).map Prod.fst ++ [w[i]'hi] =
                  (w.take ((t + 1) * s)).drop ((t - k) * s) := by
                rw [List.map_drop, List.map_take, hz_fst, hiD]
                have hi1 : i + 1 = (t + 1) * s := by rw [hi_eq, Nat.succ_mul]; omega
                have hle_i : (t - k) * s ≤ i := by
                  have : t - k ≤ t := Nat.sub_le t k
                  have := Nat.mul_le_mul_right s this
                  omega
                rw [← hi1, List.take_succ_eq_append_getElem hi,
                  List.drop_append_of_le_length (by rw [List.length_take]; omega)]
              have hblks : toBlocks s hs (((z.take i).drop (i - D)).map Prod.fst ++ [w[i]'hi]) =
                  (Wb.take (t + 1)).drop (t - k) := by
                rw [hraw]
                have hts_le : (t + 1) * s ≤ w.length :=
                  le_trans (Nat.mul_le_mul_right s (Nat.succ_le_of_lt ht_lt)) (by omega)
                have hlen_r : ((w.take ((t + 1) * s)).drop ((t - k) * s)).length / s =
                    (t + 1) - (t - k) := by
                  rw [List.length_drop, List.length_take, min_eq_left hts_le, ← Nat.sub_mul,
                    Nat.mul_div_cancel _ hs]
                apply List.ext_getElem
                · rw [length_toBlocks, hlen_r, List.length_drop, List.length_take]
                  omega
                · intro j hj₁ hj₂
                  apply Subtype.ext
                  rw [getElem_toBlocks_val, List.getElem_drop, List.getElem_take,
                    getElem_toBlocks_val]
                  have hj_b : (t - k) + j < t + 1 := by
                    rw [length_toBlocks, hlen_r] at hj₁; omega
                  rw [List.drop_drop,
                    show (t - k) * s + j * s = ((t - k) + j) * s by rw [Nat.add_mul],
                    List.drop_take,
                    show (t + 1) * s - ((t - k) + j) * s = ((t + 1) - ((t - k) + j)) * s by
                      rw [← Nat.sub_mul],
                    List.take_take, min_eq_left (by
                      have h1 : 1 ≤ (t + 1) - ((t - k) + j) := by omega
                      simpa using Nat.mul_le_mul_right s h1)]
              have hsplit_Wb : (Wb.take (t + 1)).drop (t - k) =
                  (Wb.take t).drop (t - k) ++ [Wb[t]'ht_lt] := by
                rw [List.take_succ_eq_append_getElem ht_lt,
                  List.drop_append_of_le_length (by
                    rw [List.length_take, min_eq_left (Nat.le_of_lt ht_lt)]
                    exact Nat.sub_le t k)]
              have hdl_eq :
                  (toBlocks s hs (((z.take i).drop (i - D)).map Prod.fst ++ [w[i]'hi])).dropLast =
                    (Wb.take t).drop (t - k) := by
                rw [hblks, hsplit_Wb, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                  List.dropLast_singleton, List.append_nil]
              have hne_b : toBlocks s hs
                  (((z.take i).drop (i - D)).map Prod.fst ++ [w[i]'hi]) ≠ [] := by
                rw [hblks, hsplit_Wb]
                exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              have hdl_b : (toBlocks s hs
                  (((z.take i).drop (i - D)).map Prod.fst ++ [w[i]'hi])).dropLast.length ≤ k := by
                rw [hdl_eq, List.length_drop, List.length_take]
                omega
              split_ifs
              congr 2
              apply Prod.ext
              · have hgl : ∀ (L₀ : List B) (b₀ : B) (h : L₀ ++ [b₀] ≠ []),
                    (L₀ ++ [b₀]).getLast h = b₀ := by
                  intro L₀ b₀ h
                  induction L₀ with
                  | nil => rfl
                  | cons c L₀ ih =>
                    exact (List.getLast_cons
                      (List.append_ne_nil_of_right_ne_nil L₀ (List.cons_ne_nil b₀ []))).trans
                      (ih _)
                have hgl_eq : ∀ {X Y : List B} (hXY : X = Y) (hX : X ≠ []),
                    X.getLast hX = Y.getLast (hXY ▸ hX) := by
                  rintro X _ rfl _; rfl
                rw [hgl_eq (hblks.trans hsplit_Wb) hne_b]
                exact hgl _ _ _
              · exact Subtype.ext hdl_eq
            · simp only [hmod, ↓reduceIte, ↓reduceDIte]
          have hpref_prod : ∀ (m : ℕ) (hm : m ≤ w.length),
              gZ (FreeMonoid.ofList ((tagPrev D z).take m)) =
                fN (FreeMonoid.ofList ((tagPrev k Wb).take (m / s))) := by
            intro m; induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              have hm_lt : m < w.length := Nat.lt_of_succ_le hm
              have hm_z : m < (tagPrev D z).length := by rw [length_tagPrev, hz_len]; exact hm_lt
              rw [List.take_succ_eq_append_getElem hm_z, FreeMonoid.ofList_append, map_mul,
                ihm (Nat.le_of_lt hm_lt),
                show gZ (FreeMonoid.ofList [(tagPrev D z)[m]'hm_z]) =
                  stepZ ((tagPrev D z)[m]'hm_z) from FreeMonoid.lift_eval_of _ _,
                hitem m hm_lt]
              by_cases hmod : m % s = s - 1
              · simp only [hmod, ↓reduceDIte]
                have hdiv_succ : (m + 1) / s = m / s + 1 := by
                  have hm_eq : m + 1 = (m / s + 1) * s := by
                    have := Nat.div_add_mod m s
                    rw [hmod, Nat.mul_comm] at this
                    rw [Nat.succ_mul]; omega
                  rw [hm_eq, Nat.mul_div_cancel _ hs]
                have ht_Wb : m / s < (tagPrev k Wb).length := by
                  rw [length_tagPrev]
                  by_contra hnot
                  have hle_mul : Wb.length * s ≤ (m / s) * s :=
                    Nat.mul_le_mul_right s (Nat.not_lt.mp hnot)
                  have hm_decomp := Nat.div_add_mod m s
                  rw [hmod, Nat.mul_comm] at hm_decomp
                  have hr_lt := r.isLt
                  omega
                rw [hdiv_succ, List.take_succ_eq_append_getElem ht_Wb, FreeMonoid.ofList_append,
                  map_mul]
                congr 1
                have hof1 : FreeMonoid.ofList [(tagPrev k Wb)[m / s]'ht_Wb] =
                    FreeMonoid.of ((tagPrev k Wb)[m / s]'ht_Wb) := rfl
                rw [hof1]
                congr 2
                exact (List.getElem_ofFn ht_Wb).symm
              · simp only [hmod, ↓reduceDIte, mul_one]
                have hdiv_same : (m + 1) / s = m / s := by
                  have hlt_s : m % s + 1 < s := by
                    have := Nat.mod_lt m hs; omega
                  have hm_eq : m + 1 = (m % s + 1) + (m / s) * s := by
                    have := Nat.div_add_mod m s
                    rw [Nat.mul_comm] at this
                    omega
                  rw [hm_eq, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hlt_s, Nat.zero_add]
                rw [hdiv_same]
          have hfull := hpref_prod w.length le_rfl
          have htz : (tagPrev D z).length = w.length := by rw [length_tagPrev, hz_len]
          have htW : (tagPrev k Wb).length = w.length / s := by rw [length_tagPrev, hWb_len]
          rw [← htW, List.take_length] at hfull
          rw [← htz, List.take_length] at hfull
          exact hfull
        let L_lhs : _root_.Language α :=
          {w | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧
            toBlocks s hs w ∈ ({W₀ | tagPrev k W₀ ∈ L'B} : _root_.Language B)}
        have hEq : L_lhs =
            ({w | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ ({r} : Set (Fin s))} :
              _root_.Language α) ⊓
              {w | tagMod s hs w ∈ KZ} := by
          ext w
          refine and_congr_right fun hr ↦ ?_
          have hwr : w.length % s = r.val := congrArg Fin.val hr
          change tagPrev k (toBlocks s hs w) ∈ L'B ↔
            gZ (FreeMonoid.ofList (tagPrev D (tagMod s hs w))) ∈ FN
          rw [hrecNB, hgZ_eval w hwr]
        change ModSemigroupWreathLang α W L_lhs
        rw [hEq]
        exact .inter (.of_length_mod hs {r}) (.of_tagged hs hKZ_reg hKZ_W)
      | @union K₁ K₂ _ _ ih₁ ih₂ =>
        let L₁ : _root_.Language α :=
          {w | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ toBlocks s hs w ∈ K₁}
        let L₂ : _root_.Language α :=
          {w | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ toBlocks s hs w ∈ K₂}
        have hEq : ({w : List α | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧
            toBlocks s hs w ∈ K₁ + K₂} : _root_.Language α) = L₁ + L₂ :=
          Set.ext fun w ↦ (and_congr_right fun _ ↦ _root_.Language.mem_add K₁ K₂ _).trans
            (and_or_left.trans (_root_.Language.mem_add L₁ L₂ w).symm)
        rw [hEq]
        exact .union ih₁ ih₂
      | @inter K₁ K₂ _ _ ih₁ ih₂ =>
        let L₁ : _root_.Language α :=
          {w | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ toBlocks s hs w ∈ K₁}
        let L₂ : _root_.Language α :=
          {w | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ toBlocks s hs w ∈ K₂}
        have hEq : ({w : List α | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧
            toBlocks s hs w ∈ K₁ ⊓ K₂} : _root_.Language α) = L₁ ⊓ L₂ :=
          Set.ext fun _ ↦
            ⟨fun ⟨hr, h₁, h₂⟩ ↦ ⟨⟨hr, h₁⟩, ⟨hr, h₂⟩⟩, fun ⟨⟨hr, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hr, h₁, h₂⟩⟩
        rw [hEq]
        exact .inter ih₁ ih₂
    have hrecS₀ := recognizesByDelay_of_contains hWS₀
    let φB : B → S₀ :=
      fun b ↦ ⟨η.evalList b.1, (η.mem_stableSubsemigroup_iff _).mpr ⟨b.1, b.2, rfl⟩⟩
    have hev_φB : ∀ {Wb : List B} (hWb : Wb ≠ []),
        SemigroupWithOne.evalMorph S₀ (FreeMonoid.ofList (Wb.map φB)) =
          SemigroupWithOne.coeHom S₀ ⟨η.evalList (blockFlatten Wb), by
            obtain ⟨b₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hWb
            have hlen_B : ∀ U : List B, (blockFlatten U).length = U.length * s := by
              intro U; induction U with
              | nil => rw [blockFlatten_nil]; simp
              | cons u U ih =>
                rw [blockFlatten_cons, List.length_append, u.2, ih,
                  List.length_cons, Nat.succ_mul, Nat.add_comm]
            have hq_pos : 0 < (b₀ :: rest).length := Nat.succ_pos _
            have himg : η.evalList (blockFlatten (b₀ :: rest)) ∈
                η.imageLength ((b₀ :: rest).length * s) :=
              ⟨_, hlen_B _, rfl⟩
            have hstab_mul : ∀ m : ℕ, 0 < m → η.imageLength (m * s) = η.imageLength s := by
              intro m; induction m with
              | zero => intro hm; omega
              | succ m ihm =>
                intro _
                rcases Nat.eq_zero_or_pos m with rfl | hm'
                · simp
                · rw [Nat.succ_mul, Stamp.imageLength_add, ihm hm', ← Stamp.imageLength_add,
                    ← Nat.two_mul, η.imageLength_two_mul_stabilityIndex]
            exact (η.mem_stableSubsemigroup_iff _).mpr (by rwa [hstab_mul _ hq_pos] at himg)⟩ := by
      intro Wb; induction Wb with
      | nil => intro h; exact absurd rfl h
      | cons b₀ rest ih =>
        intro _
        rcases rest with _ | ⟨b₁, rest'⟩
        · simp only [List.map_cons, List.map_nil]
          have h1 : FreeMonoid.ofList [φB b₀] = FreeMonoid.of (φB b₀) := rfl
          rw [h1, SemigroupWithOne.evalMorph_of]
          apply congrArg (SemigroupWithOne.coeHom S₀)
          apply Subtype.ext
          change η.evalList b₀.1 = η.evalList (blockFlatten [b₀])
          rw [blockFlatten_cons, blockFlatten_nil, List.append_nil]
        · have ih' := ih (List.cons_ne_nil b₁ rest')
          simp only [List.map_cons] at ih' ⊢
          have h1 : FreeMonoid.ofList (φB b₀ :: φB b₁ :: List.map φB rest') =
              FreeMonoid.of (φB b₀) * FreeMonoid.ofList (φB b₁ :: List.map φB rest') := rfl
          rw [h1, map_mul, SemigroupWithOne.evalMorph_of, ih', ← map_mul]
          apply congrArg (SemigroupWithOne.coeHom S₀)
          apply Subtype.ext
          change η.evalList b₀.1 * η.evalList (blockFlatten (b₁ :: rest')) =
            η.evalList (blockFlatten (b₀ :: b₁ :: rest'))
          rw [blockFlatten_cons b₀ (b₁ :: rest'), Stamp.evalList_append]
    let LongIdx := Σ r : Fin s, BlockAlphabet α r.val
    let longPieceLang (idx : LongIdx) : _root_.Language α :=
      {w : List α | s ≤ w.length ∧
        (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = idx.1 ∧
        lastLetters idx.1.val w = ⟨idx.2.1, le_of_eq idx.2.2⟩ ∧ w ∈ L}
    have hlong_piece : ∀ idx : LongIdx, ModSemigroupWreathLang α W (longPieceLang idx) :=
      fun ⟨r, u_suff⟩ ↦ by
        let FB : Set S₀ := {m | m.1 * η.evalList u_suff.1 ∈ FL}
        let KB : _root_.Language B := {Wb | Wb ≠ [] ∧
          SemigroupWithOne.evalMorph S₀ (FreeMonoid.ofList (Wb.map φB)) ∈
            SemigroupWithOne.coeHom S₀ '' FB}
        have hKB_delay : DelayWreathLang B V KB := hrecS₀ B φB FB
        have hEq : longPieceLang ⟨r, u_suff⟩ =
            ((({w | s ≤ w.length} : _root_.Language α) ⊓
              ({w | lastLetters r.val w ∈ ({⟨u_suff.1, le_of_eq u_suff.2⟩} : Set _)} :
                _root_.Language α)) ⊓
              ({w | (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ toBlocks s hs w ∈ KB} :
                _root_.Language α)) := by
          ext w
          change (s ≤ w.length ∧
            (⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧
            lastLetters r.val w = ⟨u_suff.1, le_of_eq u_suff.2⟩ ∧ w ∈ L) ↔
            ((s ≤ w.length ∧ lastLetters r.val w = ⟨u_suff.1, le_of_eq u_suff.2⟩) ∧
              ((⟨w.length % s, Nat.mod_lt _ hs⟩ : Fin s) = r ∧ toBlocks s hs w ∈ KB))
          refine ⟨fun ⟨hge, hr, hlast, hwL⟩ ↦ ⟨⟨hge, hlast⟩, hr, ?_⟩,
            fun ⟨⟨hge, hlast⟩, hr, hKBw⟩ ↦ ⟨hge, hr, hlast, ?_⟩⟩
          · have hwr : w.length % s = r.val := congrArg Fin.val hr
            have hWb_ne : toBlocks s hs w ≠ [] := by
              intro hnil
              have := congrArg List.length hnil
              rw [length_toBlocks, List.length_nil] at this
              have hdiv_pos : 1 ≤ w.length / s :=
                (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.one_mul]; exact hge)
              omega
            have hw_split : w = blockFlatten (toBlocks s hs w) ++ u_suff.1 := by
              rw [blockFlatten_toBlocks]
              have hsub_eq : (w.length / s) * s = w.length - r.val := by
                have := Nat.div_add_mod w.length s
                rw [hwr, Nat.mul_comm] at this; omega
              have hdrop_eq : w.drop (w.length - r.val) = u_suff.1 := congrArg Subtype.val hlast
              rw [hsub_eq, ← hdrop_eq, List.take_append_drop]
            refine ⟨hWb_ne, ?_⟩
            rw [hev_φB hWb_ne]
            simp only [Set.mem_image, SemigroupWithOne.coeHom_injective.eq_iff, exists_eq_right]
            change η.evalList (blockFlatten (toBlocks s hs w)) * η.evalList u_suff.1 ∈ FL
            rw [← Stamp.evalList_append, ← hw_split]
            exact (hFL_iff w).mpr hwL
          · have hwr : w.length % s = r.val := congrArg Fin.val hr
            rcases hKBw with ⟨hWb_ne, hmemF⟩
            rw [hev_φB hWb_ne] at hmemF
            simp only [Set.mem_image, SemigroupWithOne.coeHom_injective.eq_iff,
              exists_eq_right] at hmemF
            change η.evalList (blockFlatten (toBlocks s hs w)) * η.evalList u_suff.1 ∈ FL at hmemF
            rw [← Stamp.evalList_append] at hmemF
            have hw_split : w = blockFlatten (toBlocks s hs w) ++ u_suff.1 := by
              rw [blockFlatten_toBlocks]
              have hsub_eq : (w.length / s) * s = w.length - r.val := by
                have := Nat.div_add_mod w.length s
                rw [hwr, Nat.mul_comm] at this; omega
              have hdrop_eq : w.drop (w.length - r.val) = u_suff.1 := congrArg Subtype.val hlast
              rw [hsub_eq, ← hdrop_eq, List.take_append_drop]
            rw [← hw_split] at hmemF
            exact (hFL_iff w).mp hmemF
        rw [hEq]
        exact .inter
          (.inter (modSemigroupWreath_of_delayWreath (delayWreathLang_length_ge V s))
            (modSemigroupWreath_of_delayWreath (.of_last_letters r.val {_})))
          (hpull_blocks r hKB_delay)
    let L_short : _root_.Language α := {w : List α | w.length < s ∧ w ∈ L}
    let L_long : _root_.Language α := ⨆ idx : LongIdx, longPieceLang idx
    have hL_all : L = L_short + L_long := by
      ext w
      rw [_root_.Language.mem_add]
      change w ∈ L ↔ (w.length < s ∧ w ∈ L) ∨
        w ∈ ⋃ idx : LongIdx, (longPieceLang idx : Set (List α))
      rw [Set.mem_iUnion]
      by_cases hlt : w.length < s
      · refine ⟨fun hw ↦ Or.inl ⟨hlt, hw⟩, ?_⟩
        rintro (⟨_, hw⟩ | ⟨_, hge, _, _, _⟩)
        · exact hw
        · omega
      · have hge : s ≤ w.length := Nat.not_lt.mp hlt
        let r_w : Fin s := ⟨w.length % s, Nat.mod_lt _ hs⟩
        have hlen_lw : (lastLetters r_w.val w).1.length = r_w.val := by
          have hrw_lt : r_w.val < s := Nat.mod_lt _ hs
          rw [val_lastLetters, List.length_drop]; omega
        refine ⟨fun hw ↦ Or.inr ⟨⟨r_w, ⟨(lastLetters r_w.val w).1, hlen_lw⟩⟩,
            hge, rfl, Subtype.ext rfl, hw⟩, ?_⟩
        rintro (⟨hlt', _⟩ | ⟨_, _, _, _, hw⟩)
        · omega
        · exact hw
    rw [hL_all]
    exact .union hshort (modSemigroupWreath_iSup hlong_piece)
  · -- Inclusion 2 (`⊇`): `L(V * D * Mod) ⊆ P(V * D) ∩ Reg`
    intro L hL
    obtain ⟨M₀, _, _, hVM₀, z₀, hz₀⟩ := exists_ne_one_of_ne_trivial hV_ne
    have hWM₀ : W.Contains M₀ := delaySemigroupVariety_contains_of_monoid hVM₀
    induction hL with
    | @of_length_mod k hk S =>
      let L_mod : _root_.Language α :=
        {w : List α | (⟨w.length % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S}
      have hprog : L_mod ∈ ProgSemigroupVariety α W := by
        refine ⟨M₀, inferInstance, ⟨1⟩, inferInstance, hWM₀, fun _ ↦ 1,
          polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ ↦ by simp⟩, fun n hn ↦ ?_⟩
        refine ⟨⟨⟨⟨0, hn⟩, fun _ ↦ 1⟩, []⟩,
          if (⟨n % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S then Set.univ else ∅,
          fun x ↦ ?_, le_rfl⟩
        rw [Language.slice_eq_true_iff]
        change (⟨(List.ofFn x).length % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S ↔ _
        simp only [List.length_ofFn, SemigroupProgram.eval_singleton]
        split_ifs with hmem <;> simp [hmem]
      let φ : FreeMonoid α →* Multiplicative (ZMod k) :=
        FreeMonoid.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod k)
      have hreg : L_mod.IsRegular := by
        let _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
        have _ : Finite (Multiplicative (ZMod k)) :=
          Finite.of_equiv (ZMod k) Multiplicative.ofAdd
        have hφ : ∀ w : List α,
            Multiplicative.toAdd (φ (FreeMonoid.ofList w)) = (w.length : ZMod k) := by
          intro w; induction w with
          | nil => simp
          | cons a w ih =>
            have h1 : FreeMonoid.ofList (a :: w) = FreeMonoid.of a * FreeMonoid.ofList w := rfl
            rw [h1, map_mul, toAdd_mul, FreeMonoid.lift_eval_of, toAdd_ofAdd, ih,
              List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
        let F_zmod : Set (Multiplicative (ZMod k)) :=
          {m | (⟨(Multiplicative.toAdd m).val, (Multiplicative.toAdd m).val_lt⟩ : Fin k) ∈ S}
        have hEq : ((φ ∘ FreeMonoid.ofList) ⁻¹' F_zmod : _root_.Language α) = L_mod := by
          ext w
          change (⟨(Multiplicative.toAdd (φ (FreeMonoid.ofList w))).val, _⟩ : Fin k) ∈ S ↔ _
          simp only [hφ w, ZMod.val_natCast]
          rfl
        rw [← hEq]
        exact _root_.Language.IsRegular.of_finite_monoid φ F_zmod
      exact ⟨hprog, hreg⟩
    | @of_tagged k hk L' hreg' hW' =>
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have _ : Finite L'.SyntacticMonoid :=
        (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg'
      let L_tag : _root_.Language α := {w : List α | tagMod k hk w ∈ L'}
      have hprog : L_tag ∈ ProgSemigroupVariety α W := by
        let T := SyntacticSemigroup L'
        let FL' : Set L'.SyntacticMonoid := (L'.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L'
        refine ⟨T, inferInstance, inferInstance, inferInstance, hW', id,
          polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n ↦ by simp⟩, fun n _hn ↦ ?_⟩
        let mkInst (i : Fin n) : Instruction (Fin n) α T :=
          ⟨i, fun a ↦ ⟨L'.homSyntacticMonoid (FreeMonoid.ofList [(a, ⟨i.val % k,
            Nat.mod_lt _ hk⟩)]),
            [(a, ⟨i.val % k, Nat.mod_lt _ hk⟩)], List.cons_ne_nil _ _, rfl⟩⟩
        let insts : List (Instruction (Fin n) α T) := List.ofFn mkInst
        have hinsts_ne : insts ≠ [] := by
          intro hnil; dsimp [insts] at hnil
          have := congrArg List.length hnil
          rw [List.length_ofFn, List.length_nil] at this; omega
        let P : SemigroupProgram (Fin n) α T := ⟨insts.head hinsts_ne, insts.tail⟩
        have hPlist : semProgToList P = insts := cons_head_tail_eq insts hinsts_ne
        have hPlen : P.length ≤ n := by
          rw [← semProgToList_length, hPlist]; simp [insts]
        refine ⟨P, {t | t.1 ∈ FL'}, fun x ↦ ?_, hPlen⟩
        have hval_eval : (P.eval x).1 =
            L'.homSyntacticMonoid (FreeMonoid.ofList (tagMod k hk (List.ofFn x))) := by
          let valT : T → L'.SyntacticMonoid := fun t ↦ t.1
          have hev := evalMorph_map_hom
            ({ toFun := valT, map_mul' := fun _ _ ↦ rfl } : T →ₙ* L'.SyntacticMonoid)
            (by rw [hPlist]; exact fun h ↦ hinsts_ne (List.map_eq_nil_iff.mp h)) (P.eval x)
            (semProg_eval_eq_evalMorph P x)
          rw [evalMorph_monoid_eq_coeHom_prod, hPlist] at hev
          have hprod_eq := SemigroupWithOne.coeHom_injective hev.symm
          change (P.eval x).1 = ((insts.map (fun I ↦ I.eval x)).map valT).prod at hprod_eq
          have htag_eq : tagMod k hk (List.ofFn x) =
              List.ofFn (fun i : Fin n ↦ (x i, ⟨i.val % k, Nat.mod_lt _ hk⟩)) :=
            tagMod_ofFn k hk x
          have hlist_eq : ((insts.map (fun I ↦ I.eval x)).map valT) =
              List.ofFn (fun i : Fin n ↦ L'.homSyntacticMonoid
                (FreeMonoid.ofList [(x i, ⟨i.val % k, Nat.mod_lt _ hk⟩)])) := by
            apply List.ext_getElem
            · simp [insts]
            · intro i hi₁ hi₂
              have h1 : ((insts.map (fun I ↦ I.eval x)).map valT)[i]'hi₁ =
                  valT ((mkInst ⟨i, by rw [List.length_ofFn] at hi₂; exact hi₂⟩).eval x) := by
                simp [insts]
              rw [h1, List.getElem_ofFn]
              rfl
          rw [hprod_eq, hlist_eq, htag_eq]
          have h1 : ∀ (m : ℕ) (f : Fin m → α × Fin k),
              (List.ofFn fun i : Fin m ↦ L'.homSyntacticMonoid (FreeMonoid.ofList [f i])).prod =
                L'.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn f)) := by
            intro m; induction m with
            | zero => intro _; simp
            | succ m ih =>
              intro f
              conv_rhs =>
                rw [List.ofFn_succ, ← List.singleton_append, FreeMonoid.ofList_append, map_mul]
              rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ f i.succ)]
          exact h1 n (fun i ↦ (x i, ⟨i.val % k, Nat.mod_lt _ hk⟩))
        rw [Language.slice_eq_true_iff]
        change tagMod k hk (List.ofFn x) ∈ L' ↔ (P.eval x).1 ∈ FL'
        rw [hval_eval]
        refine ⟨fun hz ↦ ⟨_, hz, rfl⟩, ?_⟩
        rintro ⟨y, hy, heq⟩
        have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
        simp only [List.nil_append, List.append_nil] at hmy
        exact hmy.mp hy
      have hreg : L_tag.IsRegular := by
        let M' := L'.SyntacticMonoid
        let f' := L'.homSyntacticMonoid
        let FM' : Set M' := (f' ∘ FreeMonoid.ofList) '' L'
        let _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
        let stepM : α → ModTagMon k M' := fun a ↦
          { fn := fun r ↦ f' (FreeMonoid.of (a, r)), shift := ((1 : ℕ) : ZMod k) }
        let φ : FreeMonoid α →* ModTagMon k M' := FreeMonoid.lift stepM
        have hφ : ∀ w : List α,
            (φ (FreeMonoid.ofList w)).shift.val = w.length % k ∧
            (φ (FreeMonoid.ofList w)).fn ⟨0, hk⟩ = f' (FreeMonoid.ofList (tagMod k hk w)) := by
          intro w; induction w using List.reverseRecOn with
          | nil =>
            refine ⟨by change (0 : ZMod k).val = 0 % k; simp, ?_⟩
            change (1 : M') = f' 1
            exact (map_one f').symm
          | append_singleton w a ih =>
            have h1 : FreeMonoid.ofList (w ++ [a]) = FreeMonoid.ofList w * FreeMonoid.of a := by
              rw [FreeMonoid.ofList_append]; rfl
            have htag_app : tagMod k hk (w ++ [a]) =
                tagMod k hk w ++ [(a, ⟨w.length % k, Nat.mod_lt _ hk⟩)] := by
              apply List.ext_getElem
              · simp [length_tagMod]
              · intro i hi₁ hi₂
                rw [getElem_tagMod]
                by_cases hlt : i < w.length
                · rw [List.getElem_append_left hlt,
                    List.getElem_append_left (by rw [length_tagMod]; exact hlt),
                    getElem_tagMod]
                · have hEq : i = w.length := by
                    rw [length_tagMod, List.length_append, List.length_singleton] at hi₁
                    omega
                  subst hEq
                  rw [List.getElem_append_right le_rfl]
                  have hidx0 : (tagMod k hk w).length = w.length := length_tagMod k hk w
                  simp [hidx0]
            have hφ_of : φ (FreeMonoid.of a) = stepM a := FreeMonoid.lift_eval_of stepM a
            rw [h1, map_mul, hφ_of]
            refine ⟨?_, ?_⟩
            · change ((φ (FreeMonoid.ofList w)).shift + ((1 : ℕ) : ZMod k)).val =
                (w ++ [a]).length % k
              rw [ZMod.val_add, ih.1, ZMod.val_natCast,
                List.length_append, List.length_singleton, Nat.mod_add_mod, Nat.add_mod_mod]
            · change (φ (FreeMonoid.ofList w)).fn ⟨0, hk⟩ *
                f' (FreeMonoid.of (a, ⟨(0 + (φ (FreeMonoid.ofList w)).shift.val) % k,
                  Nat.mod_lt _ (NeZero.pos k)⟩)) = _
              have hfin_mod : (⟨(0 + (φ (FreeMonoid.ofList w)).shift.val) % k,
                  Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) = ⟨w.length % k, Nat.mod_lt _ hk⟩ := by
                ext; dsimp; rw [ih.1, Nat.zero_add, Nat.mod_mod]
              rw [ih.2, hfin_mod, htag_app, FreeMonoid.ofList_append, map_mul]
              rfl
        have hEq : ((φ ∘ FreeMonoid.ofList) ⁻¹' {p : ModTagMon k M' | p.fn ⟨0, hk⟩ ∈ FM'} :
            _root_.Language α) = L_tag := by
          ext w
          change (φ (FreeMonoid.ofList w)).fn ⟨0, hk⟩ ∈ FM' ↔ tagMod k hk w ∈ L'
          rw [(hφ w).2]
          refine ⟨?_, fun hw ↦ ⟨_, hw, rfl⟩⟩
          rintro ⟨y, hy, heq⟩
          have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
          simp only [List.nil_append, List.append_nil] at hmy
          exact hmy.mp hy
        rw [← hEq]
        exact _root_.Language.IsRegular.of_finite_monoid φ _
      exact ⟨hprog, hreg⟩
    | union _ _ ih₁ ih₂ =>
      exact ⟨hcl.2.2.1 α ih₁.1 ih₂.1, Cslib.Language.IsRegular.add ih₁.2 ih₂.2⟩
    | inter _ _ ih₁ ih₂ =>
      exact ⟨hcl.2.2.2.1 α ih₁.1 ih₂.1, Cslib.Language.IsRegular.inf ih₁.2 ih₂.2⟩

end Papers.arxiv_2101_07495
