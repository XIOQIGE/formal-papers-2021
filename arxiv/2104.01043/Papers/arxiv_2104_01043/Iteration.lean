module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Yohann D'Anello, Simon
   Perdrix, "Quantum Algorithms and Oracles with the Scalable ZX-calculus", arXiv:2104.01043,
   https://arxiv.org/abs/2104.01043, DOI: https://doi.org/10.4204/EPTCS.343.10. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01043.NormalForm

/-!
# Compact Structure and Iteration in Scalable Props (Lemma 3)

Compact-closed structure on `S D` for a compact monochromatic prop `D`, feedback trace, and
the diagrammatic iteration theorem (Lemma 3, `main.tex:203-210, 680-702`).

## Main definitions
- `Papers.arxiv_2104_01043.cupScalable`, `capScalable`
- `Papers.arxiv_2104_01043.feedbackTraceD`, `feedbackTrace`, `iterHom`

## Main results
- `Papers.arxiv_2104_01043.snake_left_scalable`, `snake_right_scalable`
- `Papers.arxiv_2104_01043.iteration_lemma` (Lemma 3, `main.tex:203-210`)
-/

public section

namespace Papers.arxiv_2104_01043

universe u

section Compact

/-- Cup morphism `η_a : [0] → a ⊗ a` in `S D` for a compact-closed prop `D` (`main.tex:201`). -/
def cupScalable (D : CompactMonoProp.{u}) (a : ScalableObj) :
    ScalableHom D.toMonoProp ScalableObj.unit (a.tensor a) :=
  ScalableHom.comp
    (ScalableHom.cast (show ScalableObj.wirePow 1 0 = ScalableObj.unit from rfl) rfl
      (ScalableHom.scale D.toMonoProp 1 (D.cup a.size)))
    (rewireHom D.toMonoProp (ScalableObj.wirePow 1 (a.size + a.size)) (a.tensor a) (by simp))

/-- Cap morphism `ε_a : a ⊗ a → [0]` in `S D` for a compact-closed prop `D` (`main.tex:201`). -/
def capScalable (D : CompactMonoProp.{u}) (a : ScalableObj) :
    ScalableHom D.toMonoProp (a.tensor a) ScalableObj.unit :=
  ScalableHom.comp
    (rewireHom D.toMonoProp (a.tensor a) (ScalableObj.wirePow 1 (a.size + a.size)) (by simp))
    (ScalableHom.cast rfl (show ScalableObj.wirePow 1 0 = ScalableObj.unit from rfl)
      (ScalableHom.scale D.toMonoProp 1 (D.cap a.size)))

theorem strip_cupScalable (D : CompactMonoProp.{u}) (a : ScalableObj) :
    ScalableHom.strip (cupScalable D a) =
      D.toMonoProp.castHom ScalableObj.size_unit.symm (ScalableObj.size_tensor a a).symm
        (D.cup a.size) := by
  simp only [cupScalable, ScalableHom.strip_comp, ScalableHom.strip_cast,
    ScalableHom.strip_scale_one, strip_rewireHom]
  rw [D.toMonoProp.castHom_trans, D.toMonoProp.castHom_comp_id_right, D.toMonoProp.castHom_trans]

theorem strip_capScalable (D : CompactMonoProp.{u}) (a : ScalableObj) :
    ScalableHom.strip (capScalable D a) =
      D.toMonoProp.castHom (ScalableObj.size_tensor a a).symm ScalableObj.size_unit.symm
        (D.cap a.size) := by
  simp only [capScalable, ScalableHom.strip_comp, ScalableHom.strip_cast,
    ScalableHom.strip_scale_one, strip_rewireHom]
  rw [D.toMonoProp.castHom_trans, D.toMonoProp.comp_castHom_mid, D.toMonoProp.castHom_trans,
    D.id_comp]

theorem cupScalable_swap (D : CompactMonoProp.{u}) (a : ScalableObj) :
    ScalableHom.comp (cupScalable D a) (ScalableHom.swap D.toMonoProp a a) = cupScalable D a := by
  apply strip_injective
  rw [ScalableHom.strip_comp, strip_cupScalable, ScalableHom.strip_swap]
  rw [D.toMonoProp.castHom_comp_castHom, D.cup_swap]

theorem swap_capScalable (D : CompactMonoProp.{u}) (a : ScalableObj) :
    ScalableHom.comp (ScalableHom.swap D.toMonoProp a a) (capScalable D a) = capScalable D a := by
  apply strip_injective
  rw [ScalableHom.strip_comp, strip_capScalable, ScalableHom.strip_swap]
  rw [D.toMonoProp.castHom_comp_castHom, D.swap_cap]

/-- Left snake equation in `S D` (`main.tex:154`, `s0 = s2`). -/
theorem snake_left_scalable (D : CompactMonoProp.{u}) (a : ScalableObj) :
    ScalableHom.comp
      (ScalableHom.cast (ScalableObj.tensor_unit a) (ScalableObj.tensor_assoc a a a).symm
        (ScalableHom.tensor (ScalableHom.id D.toMonoProp a) (cupScalable D a)))
      (ScalableHom.cast rfl (ScalableObj.unit_tensor a)
        (ScalableHom.tensor (capScalable D a) (ScalableHom.id D.toMonoProp a))) =
      ScalableHom.id D.toMonoProp a := by
  apply strip_injective
  rw [ScalableHom.strip_comp, ScalableHom.strip_cast, ScalableHom.strip_cast,
    ScalableHom.strip_tensor, ScalableHom.strip_tensor, strip_cupScalable, strip_capScalable,
    ScalableHom.strip_id]
  rw [D.toMonoProp.castHom_tensor_right, D.toMonoProp.castHom_tensor_left,
    D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans,
    D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans]
  have hmid : ((a.tensor a).tensor a).size = (a.size + a.size) + a.size := by
    rw [ScalableObj.size_tensor, ScalableObj.size_tensor]
  have hL : D.toMonoProp.castHom (Nat.add_zero a.size)
        (by rw [hmid, Nat.add_assoc]) (D.tensor (D.id a.size) (D.cup a.size)) =
      D.toMonoProp.castHom rfl hmid.symm
        (D.toMonoProp.castHom (Nat.add_zero a.size) (Nat.add_assoc a.size a.size a.size).symm
          (D.tensor (D.id a.size) (D.cup a.size))) := by
    rw [D.toMonoProp.castHom_trans]
  rw [hL, D.toMonoProp.comp_castHom_mid, D.toMonoProp.castHom_trans]
  exact D.snake_left a.size

/-- Right snake equation in `S D` (`main.tex:154`, `s2 = s1`). -/
theorem snake_right_scalable (D : CompactMonoProp.{u}) (a : ScalableObj) :
    ScalableHom.comp
      (ScalableHom.cast (ScalableObj.unit_tensor a) (ScalableObj.tensor_assoc a a a)
        (ScalableHom.tensor (cupScalable D a) (ScalableHom.id D.toMonoProp a)))
      (ScalableHom.cast rfl (ScalableObj.tensor_unit a)
        (ScalableHom.tensor (ScalableHom.id D.toMonoProp a) (capScalable D a))) =
      ScalableHom.id D.toMonoProp a := by
  apply strip_injective
  rw [ScalableHom.strip_comp, ScalableHom.strip_cast, ScalableHom.strip_cast,
    ScalableHom.strip_tensor, ScalableHom.strip_tensor, strip_cupScalable, strip_capScalable,
    ScalableHom.strip_id]
  rw [D.toMonoProp.castHom_tensor_left, D.toMonoProp.castHom_tensor_right,
    D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans,
    D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans]
  have hmid : (a.tensor (a.tensor a)).size = a.size + (a.size + a.size) := by
    rw [ScalableObj.size_tensor, ScalableObj.size_tensor]
  have hL : D.toMonoProp.castHom (Nat.zero_add a.size)
        (by rw [hmid, ← Nat.add_assoc]) (D.tensor (D.cup a.size) (D.id a.size)) =
      D.toMonoProp.castHom rfl hmid.symm
        (D.toMonoProp.castHom (Nat.zero_add a.size) (Nat.add_assoc a.size a.size a.size)
          (D.tensor (D.cup a.size) (D.id a.size))) := by
    rw [D.toMonoProp.castHom_trans]
  rw [hL, D.toMonoProp.comp_castHom_mid, D.toMonoProp.castHom_trans]
  exact D.snake_right a.size

/-- Feedback trace in `D` of a morphism `g : (n + m) → (m + n)` along `m` wires. -/
def feedbackTraceD (D : CompactMonoProp.{u}) {n m : ℕ} (g : D.Hom (n + m) (m + n)) : D.Hom n n :=
  D.comp (D.toMonoProp.castHom (Nat.add_zero n) (Nat.add_assoc n m m).symm
      (D.tensor (D.id n) (D.cup m)))
    (D.comp (D.tensor g (D.id m))
      (D.comp (D.toMonoProp.castHom (Nat.add_assoc m n m).symm (Nat.add_assoc m m n).symm
          (D.tensor (D.id m) (D.swap n m)))
        (D.toMonoProp.castHom rfl (Nat.zero_add n) (D.tensor (D.cap m) (D.id n)))))

/-- Feedback trace of an endomorphism `g : (a ⊗ c) → (c ⊗ a)` along the feedback wire `c`
using the compact-closed cup `η_c` and cap `ε_c` (`main.tex:207`). -/
def feedbackTrace (D : CompactMonoProp.{u}) {a c : ScalableObj}
    (g : ScalableHom D.toMonoProp (a.tensor c) (c.tensor a)) :
    ScalableHom D.toMonoProp a a :=
  let step1 : ScalableHom D.toMonoProp a ((a.tensor c).tensor c) :=
    ScalableHom.cast (ScalableObj.tensor_unit a) (ScalableObj.tensor_assoc a c c).symm
      (ScalableHom.tensor (ScalableHom.id D.toMonoProp a) (cupScalable D c))
  let step2 : ScalableHom D.toMonoProp ((a.tensor c).tensor c) ((c.tensor a).tensor c) :=
    ScalableHom.tensor g (ScalableHom.id D.toMonoProp c)
  let step3 : ScalableHom D.toMonoProp ((c.tensor a).tensor c) ((c.tensor c).tensor a) :=
    ScalableHom.cast (ScalableObj.tensor_assoc c a c).symm (ScalableObj.tensor_assoc c c a).symm
      (ScalableHom.tensor (ScalableHom.id D.toMonoProp c) (ScalableHom.swap D.toMonoProp a c))
  let step4 : ScalableHom D.toMonoProp ((c.tensor c).tensor a) a :=
    ScalableHom.cast rfl (ScalableObj.unit_tensor a)
      (ScalableHom.tensor (capScalable D c) (ScalableHom.id D.toMonoProp a))
  ScalableHom.comp step1 (ScalableHom.comp step2 (ScalableHom.comp step3 step4))

theorem strip_feedbackTrace (D : CompactMonoProp.{u}) {a c : ScalableObj}
    (g : ScalableHom D.toMonoProp (a.tensor c) (c.tensor a)) :
    ScalableHom.strip (feedbackTrace D g) =
      feedbackTraceD D (D.toMonoProp.castHom (ScalableObj.size_tensor a c)
        (ScalableObj.size_tensor c a) (ScalableHom.strip g)) := by
  simp only [feedbackTrace, feedbackTraceD, ScalableHom.strip_comp, ScalableHom.strip_cast,
    ScalableHom.strip_tensor, strip_cupScalable, strip_capScalable, ScalableHom.strip_id,
    ScalableHom.strip_swap]
  rw [D.toMonoProp.castHom_tensor_right, D.toMonoProp.castHom_tensor_right,
    D.toMonoProp.castHom_tensor_left, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans,
    D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans,
    D.toMonoProp.castHom_trans]
  have hmid1 : ((a.tensor c).tensor c).size = (a.size + c.size) + c.size := by
    rw [ScalableObj.size_tensor, ScalableObj.size_tensor]
  have hmid2 : ((c.tensor a).tensor c).size = (c.size + a.size) + c.size := by
    rw [ScalableObj.size_tensor, ScalableObj.size_tensor]
  have hmid3 : ((c.tensor c).tensor a).size = (c.size + c.size) + a.size := by
    rw [ScalableObj.size_tensor, ScalableObj.size_tensor]
  have hg : D.toMonoProp.castHom (ScalableObj.size_tensor (a.tensor c) c).symm
        (ScalableObj.size_tensor (c.tensor a) c).symm
        (D.tensor (ScalableHom.strip g) (D.id c.size)) =
      D.toMonoProp.castHom hmid1.symm hmid2.symm
        (D.tensor (D.toMonoProp.castHom (ScalableObj.size_tensor a c) (ScalableObj.size_tensor c a)
          (ScalableHom.strip g)) (D.id c.size)) := by
    rw [D.toMonoProp.castHom_tensor_left, D.toMonoProp.castHom_trans]
  have hs1 : D.toMonoProp.castHom (Nat.add_zero a.size)
        (by rw [hmid1, Nat.add_assoc]) (D.tensor (D.id a.size) (D.cup c.size)) =
      D.toMonoProp.castHom rfl hmid1.symm
        (D.toMonoProp.castHom (Nat.add_zero a.size) (Nat.add_assoc a.size c.size c.size).symm
          (D.tensor (D.id a.size) (D.cup c.size))) := by
    rw [D.toMonoProp.castHom_trans]
  have hs3 : D.toMonoProp.castHom (by rw [hmid2, Nat.add_assoc]) (by rw [hmid3, Nat.add_assoc])
        (D.tensor (D.id c.size) (D.swap a.size c.size)) =
      D.toMonoProp.castHom hmid2.symm hmid3.symm
        (D.toMonoProp.castHom (Nat.add_assoc c.size a.size c.size).symm
          (Nat.add_assoc c.size c.size a.size).symm
          (D.tensor (D.id c.size) (D.swap a.size c.size))) := by
    rw [D.toMonoProp.castHom_trans]
  have hs4 : D.toMonoProp.castHom (by rw [hmid3]) (Nat.zero_add a.size)
        (D.tensor (D.cap c.size) (D.id a.size)) =
      D.toMonoProp.castHom hmid3.symm rfl
        (D.toMonoProp.castHom rfl (Nat.zero_add a.size)
          (D.tensor (D.cap c.size) (D.id a.size))) := by
    rw [D.toMonoProp.castHom_trans]
  rw [hg, hs1, hs3, hs4,
    D.toMonoProp.castHom_comp_castHom, D.toMonoProp.castHom_comp_castHom,
    D.toMonoProp.castHom_comp_castHom, D.toMonoProp.castHom_rfl]

/-- The feedback wire `[k * |a|]` (equal to `[0]` when `k * |a| = 0`). -/
@[expose] def feedbackObj (k : ℕ) (a : ScalableObj) : ScalableObj :=
  match k * a.size with
  | 0 => ScalableObj.unit
  | n + 1 => ScalableObj.wire n.succPNat

@[simp] theorem size_feedbackObj (k : ℕ) (a : ScalableObj) :
    (feedbackObj k a).size = k * a.size := by
  unfold feedbackObj
  split <;> simp_all

/-- The iteration diagram (`main.tex:207`, `iter0`): for `f : a → a` and `k : ℕ`, thicken
`[f]` by `k + 1`, gather the input `[|a|] ⊗ [k|a|] → [(k+1)|a|]`, divide the output
`[(k+1)|a|] → [k|a|] ⊗ [|a|]`, and feed the `[k|a|]` wire back via `feedbackTrace`. -/
def iterHom (D : CompactMonoProp.{u}) (k : ℕ) {a : ScalableObj}
    (f : ScalableHom D.toMonoProp a a) :
    ScalableHom D.toMonoProp a.box a.box :=
  let kp : ℕ+ := k.succPNat
  let hsz : (a.box.tensor (feedbackObj k a)).size = (a.box.thicken kp).size := by
    simp only [ScalableObj.size_tensor, ScalableObj.size_box, size_feedbackObj,
      ScalableObj.size_thicken, kp]
    change a.size + k * a.size = (k + 1) * a.size
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  let hsz' : (a.box.thicken kp).size = ((feedbackObj k a).tensor a.box).size := by
    simp only [ScalableObj.size_tensor, ScalableObj.size_box, size_feedbackObj,
      ScalableObj.size_thicken, kp]
    change (k + 1) * a.size = k * a.size + a.size
    rw [Nat.add_mul, Nat.one_mul]
  let body : ScalableHom D.toMonoProp
      (a.box.tensor (feedbackObj k a)) ((feedbackObj k a).tensor a.box) :=
    ScalableHom.comp
      (rewireHom D.toMonoProp (a.box.tensor (feedbackObj k a)) (a.box.thicken kp) hsz)
      (ScalableHom.comp (thickenHom kp (boxHom f))
        (rewireHom D.toMonoProp (a.box.thicken kp) ((feedbackObj k a).tensor a.box) hsz'))
  feedbackTrace D body

/-- Changing the intermediate endpoint of a composition of cast morphisms does not change it. -/
private theorem comp_castHom_reassoc {D : MonoProp.{u}} {a a' b₁ b₂ M₁ M₂ c c' : ℕ}
    (ha : a = a') (hb₁ : b₁ = M₁) (hb₂ : b₂ = M₁)
    (hb₁' : b₁ = M₂) (hb₂' : b₂ = M₂) (hc : c = c')
    (f : D.Hom a b₁) (g : D.Hom b₂ c) :
    D.comp (D.castHom ha hb₁ f) (D.castHom hb₂ hc g) =
      D.comp (D.castHom ha hb₁' f) (D.castHom hb₂' hc g) := by
  have hM : M₁ = M₂ := hb₁.symm.trans hb₁'
  subst hM; rfl

/-- Base case (`m = 0`) of `feedbackTraceD`: tracing over `0` wires is trivial. -/
private theorem feedbackTraceD_zero (D : CompactMonoProp.{u}) {n : ℕ}
    (g : D.Hom (n + 0) (0 + n)) :
    feedbackTraceD D g = D.toMonoProp.castHom (Nat.add_zero n) (Nat.zero_add n) g := by
  simp only [feedbackTraceD, D.cup_zero, D.cap_zero, D.tensor_id]
  have hsw : D.tensor (D.id 0) (D.swap n 0) =
      D.toMonoProp.castHom (Nat.zero_add (n + 0)).symm (Nat.zero_add (0 + n)).symm
        (D.toMonoProp.castHom (Nat.add_zero n).symm (Nat.zero_add n).symm (D.id n)) := by
    have h0 : D.toMonoProp.castHom (Nat.zero_add (n + 0)) (Nat.zero_add (0 + n))
        (D.tensor (D.id 0) (D.swap n 0)) = D.swap n 0 := D.zero_tensor (D.swap n 0)
    have h1 := congrArg (D.toMonoProp.castHom (Nat.zero_add (n + 0)).symm
      (Nat.zero_add (0 + n)).symm) h0
    rw [D.toMonoProp.castHom_trans, D.toMonoProp.castHom_rfl] at h1
    rw [h1]
    have h2 : D.toMonoProp.castHom (Nat.add_zero n) (Nat.zero_add n) (D.swap n 0) = D.id n :=
      D.toMonoProp.swap_zero_right n
    have h3 := congrArg (D.toMonoProp.castHom (Nat.add_zero n).symm (Nat.zero_add n).symm) h2
    rw [D.toMonoProp.castHom_trans, D.toMonoProp.castHom_rfl] at h3
    rw [h3]
  have hg0 : D.tensor g (D.id 0) =
      D.toMonoProp.castHom (Nat.add_zero (n + 0)).symm (Nat.add_zero (0 + n)).symm g := by
    have h0 : D.toMonoProp.castHom (Nat.add_zero (n + 0)) (Nat.add_zero (0 + n))
        (D.tensor g (D.id 0)) = g := D.tensor_zero g
    have h1 := congrArg (D.toMonoProp.castHom (Nat.add_zero (n + 0)).symm
      (Nat.add_zero (0 + n)).symm) h0
    rw [D.toMonoProp.castHom_trans, D.toMonoProp.castHom_rfl] at h1
    exact h1
  rw [hsw, hg0, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans,
    D.toMonoProp.castHom_comp_id_left,
    D.toMonoProp.castHom_comp_id_right, D.toMonoProp.castHom_trans]
  have hidn : D.toMonoProp.castHom (show n = 0 + n + 0 by omega) (show n = n by rfl) (D.id n) =
      D.toMonoProp.castHom rfl (show 0 + n + 0 = n by omega) (D.id (0 + n + 0)) :=
    D.toMonoProp.castHom_id_eq _ _ rfl _
  rw [hidn, D.toMonoProp.castHom_comp_id_right, D.toMonoProp.castHom_trans,
    D.toMonoProp.castHom_trans]

/-- Yanking a `n`-wire loop out of a `(n + m)`-wire feedback trace in `D`. -/
private theorem feedbackTraceD_yank (D : CompactMonoProp.{u}) {n m : ℕ}
    (F : D.Hom n n) (H : D.Hom (n + m) (m + n)) :
    feedbackTraceD D
      (D.toMonoProp.castHom rfl (Nat.add_assoc n m n).symm
        (D.tensor F H)) =
      D.comp F (feedbackTraceD D H) := by
  -- Step 1: Isolate `F` on the first `n` wires via `tensor_comp` and `id_comp`
  have hsplitF : D.tensor F H = D.comp (D.tensor F (D.id (n + m))) (D.tensor (D.id n) H) := by
    rw [D.tensor_comp, D.comp_id, D.id_comp]
  have hpullF : D.comp
      (D.toMonoProp.castHom (Nat.add_zero n) (Nat.add_assoc n (n + m) (n + m)).symm
        (D.tensor (D.id n) (D.cup (n + m))))
      (D.tensor (D.toMonoProp.castHom rfl (Nat.add_assoc n m n).symm
        (D.tensor F H)) (D.id (n + m))) =
      D.comp F (D.comp
        (D.toMonoProp.castHom (Nat.add_zero n) (Nat.add_assoc n (n + m) (n + m)).symm
          (D.tensor (D.id n) (D.cup (n + m))))
        (D.tensor (D.toMonoProp.castHom rfl (Nat.add_assoc n m n).symm
          (D.tensor (D.id n) H)) (D.id (n + m)))) := by
    rw [hsplitF, D.toMonoProp.castHom_comp]
    have htid : D.tensor
        (D.comp (D.toMonoProp.castHom rfl rfl (D.tensor F (D.id (n + m))))
          (D.toMonoProp.castHom rfl (Nat.add_assoc n m n).symm (D.tensor (D.id n) H)))
        (D.id (n + m)) =
        D.comp (D.tensor (D.toMonoProp.castHom rfl rfl (D.tensor F (D.id (n + m)))) (D.id (n + m)))
          (D.tensor (D.toMonoProp.castHom rfl (Nat.add_assoc n m n).symm (D.tensor (D.id n) H))
            (D.id (n + m))) := by
      rw [D.tensor_comp, D.id_comp]
    rw [htid, ← D.comp_assoc, ← D.comp_assoc]
    congr 1
    have ht1 : D.tensor (D.toMonoProp.castHom rfl rfl
          (D.tensor F (D.id (n + m)))) (D.id (n + m)) =
        D.toMonoProp.castHom (Nat.add_assoc n (n + m) (n + m)).symm
          (Nat.add_assoc n (n + m) (n + m)).symm
          (D.tensor F (D.id ((n + m) + (n + m)))) := by
      rw [D.toMonoProp.castHom_rfl]
      have h := congrArg (D.toMonoProp.castHom (Nat.add_assoc n (n + m) (n + m)).symm
        (Nat.add_assoc n (n + m) (n + m)).symm)
        (D.tensor_assoc F (D.id (n + m)) (D.id (n + m)))
      rw [D.tensor_id] at h
      change D.toMonoProp.castHom _ _ (D.toMonoProp.castHom _ _ _) = _ at h
      rw [D.toMonoProp.castHom_trans, D.toMonoProp.castHom_rfl] at h
      exact h
    rw [ht1, D.toMonoProp.castHom_comp_castHom, D.tensor_comp, D.id_comp, D.comp_id]
    have ht2 : D.tensor F (D.cup (n + m)) =
        D.comp (D.tensor F (D.id 0)) (D.tensor (D.id n) (D.cup (n + m))) := by
      rw [D.tensor_comp, D.comp_id, D.id_comp]
    rw [ht2, D.toMonoProp.castHom_comp]
    have hf0 : D.toMonoProp.castHom (Nat.add_zero n) rfl (D.tensor F (D.id 0)) =
        D.toMonoProp.castHom rfl (Nat.add_zero n).symm F := by
      have h0 : D.toMonoProp.castHom (Nat.add_zero n) (Nat.add_zero n) (D.tensor F (D.id 0)) = F :=
        D.tensor_zero F
      conv_rhs => rw [← h0]
      rw [D.toMonoProp.castHom_trans]
    rw [hf0, D.toMonoProp.comp_castHom_mid, D.toMonoProp.castHom_trans]
  simp only [feedbackTraceD]
  rw [← D.comp_assoc, hpullF, D.comp_assoc, D.comp_assoc]
  congr 1
  -- Step 2: Expand `D.cup (n + m)`, `D.cap (n + m)`, and `D.swap n (n + m)` via `swap_add_right`,
  -- then simplify the 5-wire diagram `(n, n, n, m, m)` in 5 clean algebraic rewrites!
  rw [D.cup_add n m, D.cap_add n m]
  have hsw_nm : D.swap n (n + m) =
      D.toMonoProp.castHom (Nat.add_assoc n n m) rfl
        (D.comp (D.tensor (D.swap n n) (D.id m))
          (D.toMonoProp.castHom (Nat.add_assoc n n m).symm (Nat.add_assoc n m n).symm
            (D.tensor (D.id n) (D.swap n m)))) := by
    have h := congrArg (D.toMonoProp.castHom (Nat.add_assoc n n m) rfl)
      (D.toMonoProp.swap_add_right n n m)
    rw [D.toMonoProp.castHom_trans, D.toMonoProp.castHom_rfl] at h
    exact h.symm
  rw [hsw_nm]
  -- Now group every layer on the 5 wires `(n₁, n₂, n₃, m₁, m₂)` with explicit casts:
  -- Layer 1: `id n ⊗ (cup n ⊗ cup m) : n → n + ((n + n) + (m + m))`
  -- Layer 2: `(id (n + n) ⊗ (swap n m ⊗ id m))`
  -- Layer 3: `((id n ⊗ H) ⊗ id (n + m))`
  -- Layer 4: `(id (n + m) ⊗ (swap n n ⊗ id m))`
  -- Layer 5: `(id (n + m) ⊗ (id n ⊗ swap n m))`
  -- Layer 6: `((id n ⊗ swap m n) ⊗ id (m + n))`
  -- Layer 7: `((cap n ⊗ cap m) ⊗ id n)`
  -- Express Layers 1..7 cleanly in `D` by flattening compositions via `tensor_comp`:
  have hL12 : D.toMonoProp.castHom (Nat.add_zero n) (Nat.add_assoc n (n + m) (n + m)).symm
      (D.tensor (D.id n) (D.comp
        (D.toMonoProp.castHom (Nat.zero_add 0)
          (show (n + n) + (m + m) = n + ((n + m) + m) by omega)
          (D.tensor (D.cup n) (D.cup m)))
        (D.toMonoProp.castHom (show n + (n + m) + m = n + ((n + m) + m) by omega)
          (show n + (m + n) + m = (n + m) + (n + m) by omega)
          (D.tensor (D.tensor (D.id n) (D.swap n m)) (D.id m))))) =
      D.comp
        (D.toMonoProp.castHom (Nat.add_zero n) (show n + ((n + n) + (m + m)) =
          (n + n) + ((n + m) + m) by omega)
          (D.tensor (D.id n) (D.tensor (D.cup n) (D.cup m))))
        (D.toMonoProp.castHom rfl (show (n + n) + ((m + n) + m) = (n + (n + m)) + (n + m) by omega)
          (D.tensor (D.id (n + n)) (D.tensor (D.swap n m) (D.id m)))) := by
    have hsplit : D.tensor (D.id n) (D.comp
        (D.toMonoProp.castHom (Nat.zero_add 0)
          (show (n + n) + (m + m) = n + ((n + m) + m) by omega)
          (D.tensor (D.cup n) (D.cup m)))
        (D.toMonoProp.castHom (show n + (n + m) + m = n + ((n + m) + m) by omega)
          (show n + (m + n) + m = (n + m) + (n + m) by omega)
          (D.tensor (D.tensor (D.id n) (D.swap n m)) (D.id m)))) =
        D.comp
          (D.tensor (D.id n) (D.toMonoProp.castHom (Nat.zero_add 0)
            (show (n + n) + (m + m) = n + ((n + m) + m) by omega)
            (D.tensor (D.cup n) (D.cup m))))
          (D.tensor (D.id n) (D.toMonoProp.castHom (show n + (n + m) + m =
            n + ((n + m) + m) by omega)
            (show n + (m + n) + m = (n + m) + (n + m) by omega)
            (D.tensor (D.tensor (D.id n) (D.swap n m)) (D.id m)))) := by
      rw [D.tensor_comp, D.id_comp]
    rw [hsplit, D.castHom_comp, D.castHom_tensor_right, D.castHom_tensor_right,
      D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans]
    have hmid : D.toMonoProp.castHom (by omega) (by omega)
        (D.tensor (D.id n) (D.tensor (D.tensor (D.id n) (D.swap n m)) (D.id m))) =
        D.tensor (D.id (n + n)) (D.tensor (D.swap n m) (D.id m)) := by
      have t1 : D.toMonoProp.castHom (Nat.add_assoc n n (n + m)) (Nat.add_assoc n n (m + n))
          (D.tensor (D.id (n + n)) (D.swap n m)) =
          D.tensor (D.id n) (D.tensor (D.id n) (D.swap n m)) := by
        rw [← D.tensor_id]; exact D.tensor_assoc (D.id n) (D.id n) (D.swap n m)
      have t2 : D.toMonoProp.castHom (Nat.add_assoc (n + n) (n + m) m)
          (Nat.add_assoc (n + n) (m + n) m)
          (D.tensor (D.tensor (D.id (n + n)) (D.swap n m)) (D.id m)) =
          D.tensor (D.id (n + n)) (D.tensor (D.swap n m) (D.id m)) :=
        D.tensor_assoc (D.id (n + n)) (D.swap n m) (D.id m)
      have t3 : D.toMonoProp.castHom (Nat.add_assoc n (n + (n + m)) m)
          (Nat.add_assoc n (n + (m + n)) m)
          (D.tensor (D.tensor (D.id n) (D.tensor (D.id n) (D.swap n m))) (D.id m)) =
          D.tensor (D.id n) (D.tensor (D.tensor (D.id n) (D.swap n m)) (D.id m)) :=
        D.tensor_assoc (D.id n) (D.tensor (D.id n) (D.swap n m)) (D.id m)
      rw [← t3, ← t1, D.castHom_tensor_left, D.toMonoProp.castHom_trans,
        D.toMonoProp.castHom_trans, ← t2]
    have h' := congrArg (D.toMonoProp.castHom
      (show (n + n) + ((n + m) + m) = n + (n + ((n + m) + m)) by omega)
      (show (n + n) + ((m + n) + m) = (n + (n + m)) + (n + m) by omega)) hmid
    rw [D.toMonoProp.castHom_trans] at h'
    rw [h']
    exact comp_castHom_reassoc _ _ _ _ _ _ _ _
  have hL45 : D.toMonoProp.castHom (Nat.add_assoc (n + m) n (n + m)).symm
      (Nat.add_assoc (n + m) (n + m) n).symm
      (D.tensor (D.id (n + m)) (D.toMonoProp.castHom (Nat.add_assoc n n m) rfl
        (D.comp (D.tensor (D.swap n n) (D.id m))
          (D.toMonoProp.castHom (Nat.add_assoc n n m).symm (Nat.add_assoc n m n).symm
            (D.tensor (D.id n) (D.swap n m)))))) =
      D.comp
        (D.toMonoProp.castHom (show (n + m) + ((n + n) + m) = ((n + m) + n) + (n + m) by omega) rfl
          (D.tensor (D.id (n + m)) (D.tensor (D.swap n n) (D.id m))))
        (D.toMonoProp.castHom (show (n + m) + (n + (n + m)) = (n + m) + ((n + n) + m) by omega)
          (show (n + m) + (n + (m + n)) = ((n + m) + (n + m)) + n by omega)
          (D.tensor (D.id (n + m)) (D.tensor (D.id n) (D.swap n m)))) := by
    rw [D.castHom_tensor_right, D.toMonoProp.castHom_trans]
    have hsplit : D.tensor (D.id (n + m)) (D.comp (D.tensor (D.swap n n) (D.id m))
        (D.toMonoProp.castHom (Nat.add_assoc n n m).symm (Nat.add_assoc n m n).symm
          (D.tensor (D.id n) (D.swap n m)))) =
        D.comp (D.tensor (D.id (n + m)) (D.tensor (D.swap n n) (D.id m)))
          (D.tensor (D.id (n + m))
            (D.toMonoProp.castHom (Nat.add_assoc n n m).symm (Nat.add_assoc n m n).symm
              (D.tensor (D.id n) (D.swap n m)))) := by
      rw [D.tensor_comp, D.id_comp]
    rw [hsplit, D.castHom_comp, D.castHom_tensor_right, D.toMonoProp.castHom_trans]
  have hL67 : D.toMonoProp.castHom rfl (Nat.zero_add n)
      (D.tensor (D.comp
        (D.toMonoProp.castHom (show n + (m + n) + m = (n + m) + (n + m) by omega)
          (show n + (n + m) + m = (n + n) + (m + m) by omega)
          (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id m)))
        (D.toMonoProp.castHom rfl (Nat.zero_add 0) (D.tensor (D.cap n) (D.cap m)))) (D.id n)) =
      D.comp
        (D.toMonoProp.castHom (show (n + (m + n)) + (m + n) = ((n + m) + (n + m)) + n by omega)
          (show (n + (n + m)) + (m + n) = ((n + n) + (m + m)) + n by omega)
          (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id (m + n))))
        (D.toMonoProp.castHom rfl (show (0 + 0) + n = n by omega)
          (D.tensor (D.tensor (D.cap n) (D.cap m)) (D.id n))) := by
    have hsplit : D.tensor (D.comp
        (D.toMonoProp.castHom (show n + (m + n) + m = (n + m) + (n + m) by omega)
          (show n + (n + m) + m = (n + n) + (m + m) by omega)
          (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id m)))
        (D.toMonoProp.castHom rfl (Nat.zero_add 0) (D.tensor (D.cap n) (D.cap m)))) (D.id n) =
        D.comp
          (D.tensor (D.toMonoProp.castHom (show n + (m + n) + m = (n + m) + (n + m) by omega)
            (show n + (n + m) + m = (n + n) + (m + m) by omega)
            (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id m))) (D.id n))
          (D.tensor (D.toMonoProp.castHom rfl (Nat.zero_add 0) (D.tensor (D.cap n) (D.cap m)))
            (D.id n)) := by
      rw [D.tensor_comp, D.id_comp]
    rw [hsplit, D.castHom_comp, D.castHom_tensor_left, D.castHom_tensor_left,
      D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans]
    congr 1
    have ht : D.toMonoProp.castHom (Nat.add_assoc (n + (m + n)) m n)
        (Nat.add_assoc (n + (n + m)) m n)
        (D.tensor (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id m)) (D.id n)) =
        D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id (m + n)) := by
      rw [← D.tensor_id]; exact D.tensor_assoc (D.tensor (D.id n) (D.swap m n)) (D.id m) (D.id n)
    rw [← ht, D.toMonoProp.castHom_trans]
  rw [hL12, hL45, hL67]
  -- Helper: pushing `D.comp` out of `D.tensor (D.tensor (D.id n) ·) (D.id m)`
  have htc : ∀ {x y z : ℕ} (p : D.Hom x y) (q : D.Hom y z),
      D.tensor (D.tensor (D.id n) (D.comp p q)) (D.id m) =
        D.comp (D.tensor (D.tensor (D.id n) p) (D.id m))
          (D.tensor (D.tensor (D.id n) q) (D.id m)) := fun p q ↦ by
    rw [D.tensor_comp, D.tensor_comp, D.id_comp, D.id_comp]
  -- Rewrite A: commute Layer 5 (`id (n + m) ⊗ (id n ⊗ swap n m)`) past Layer 6 (`(id n ⊗ swap m n)
  -- ⊗ id (m + n)`)
  have h56 : D.comp
      (D.toMonoProp.castHom (show (n + m) + (n + (n + m)) = (n + m) + ((n + n) + m) by omega)
        (show (n + m) + (n + (m + n)) = ((n + m) + (n + m)) + n by omega)
        (D.tensor (D.id (n + m)) (D.tensor (D.id n) (D.swap n m))))
      (D.toMonoProp.castHom (show (n + (m + n)) + (m + n) = ((n + m) + (n + m)) + n by omega)
        (show (n + (n + m)) + (m + n) = ((n + n) + (m + m)) + n by omega)
        (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id (m + n)))) =
      D.comp
        (D.toMonoProp.castHom (show (n + (m + n)) + (n + m) = (n + m) + ((n + n) + m) by omega)
          (show (n + (n + m)) + (n + m) = (n + (n + m)) + (n + m) by omega)
          (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id (n + m))))
        (D.toMonoProp.castHom rfl (show (n + (n + m)) + (m + n) = ((n + n) + (m + m)) + n by omega)
          (D.tensor (D.id (n + (n + m))) (D.swap n m))) := by
    have hA : D.toMonoProp.castHom (show (n + m) + (n + (n + m)) = (n + (m + n)) + (n + m) by omega)
        (show (n + m) + (n + (m + n)) = (n + (m + n)) + (m + n) by omega)
        (D.tensor (D.id (n + m)) (D.tensor (D.id n) (D.swap n m))) =
        D.tensor (D.id (n + (m + n))) (D.swap n m) := by
      have t1 : D.toMonoProp.castHom (Nat.add_assoc (n + m) n (n + m))
          (Nat.add_assoc (n + m) n (m + n))
          (D.tensor (D.id ((n + m) + n)) (D.swap n m)) =
          D.tensor (D.id (n + m)) (D.tensor (D.id n) (D.swap n m)) := by
        rw [← D.tensor_id]; exact D.tensor_assoc (D.id (n + m)) (D.id n) (D.swap n m)
      have hcast := D.castHom_id (Nat.add_assoc n m n)
      rw [← hcast, D.castHom_tensor_left, ← t1, D.toMonoProp.castHom_trans]
    have hcomp : D.comp (D.tensor (D.id (n + (m + n))) (D.swap n m))
        (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id (m + n))) =
        D.comp (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id (n + m)))
          (D.tensor (D.id (n + (n + m))) (D.swap n m)) := by
      rw [D.tensor_comp, D.tensor_comp, D.id_comp, D.comp_id, D.comp_id, D.id_comp]
    have hcomp' := congrArg (D.toMonoProp.castHom
      (show (n + (m + n)) + (n + m) = (n + m) + ((n + n) + m) by omega)
      (show (n + (n + m)) + (m + n) = ((n + n) + (m + m)) + n by omega)) hcomp
    rw [D.castHom_comp, D.castHom_comp] at hcomp'
    rw [← hcomp', ← hA, D.toMonoProp.castHom_trans]
    exact comp_castHom_reassoc _ _ _ _ _ _ _ _
  -- Rewrite B: merge Layer 4 (`id (n + m) ⊗ (swap n n ⊗ id m)`) with swapped Layer 6 (`(id n ⊗ swap
  -- m n) ⊗ id (n + m)`)
  -- via `swap_add_left m n n` into `((id n ⊗ swap (m + n) n) ⊗ id m)`!
  have h46 : D.comp
      (D.toMonoProp.castHom (show (n + m) + ((n + n) + m) = ((n + m) + n) + (n + m) by omega) rfl
        (D.tensor (D.id (n + m)) (D.tensor (D.swap n n) (D.id m))))
      (D.toMonoProp.castHom (show (n + (m + n)) + (n + m) = (n + m) + ((n + n) + m) by omega)
        (show (n + (n + m)) + (n + m) = (n + (n + m)) + (n + m) by omega)
        (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id (n + m)))) =
      D.toMonoProp.castHom (show (n + ((m + n) + n)) + m = ((n + m) + n) + (n + m) by omega)
        (show (n + (n + (m + n))) + m = (n + (n + m)) + (n + m) by omega)
        (D.tensor (D.tensor (D.id n) (D.swap (m + n) n)) (D.id m)) := by
    have hhex := D.swap_add_left m n n
    have hm := congrArg (fun x ↦ D.tensor (D.tensor (D.id n) x) (D.id m)) hhex
    rw [htc] at hm
    have hA : D.toMonoProp.castHom (show (n + m) + ((n + n) + m) = (n + (m + (n + n))) + m by omega)
        (show (n + m) + ((n + n) + m) = (n + (m + (n + n))) + m by omega)
        (D.tensor (D.id (n + m)) (D.tensor (D.swap n n) (D.id m))) =
        D.tensor (D.tensor (D.id n) (D.tensor (D.id m) (D.swap n n))) (D.id m) := by
      have t1 : D.toMonoProp.castHom (Nat.add_assoc n m (n + n)) (Nat.add_assoc n m (n + n))
          (D.tensor (D.id (n + m)) (D.swap n n)) =
          D.tensor (D.id n) (D.tensor (D.id m) (D.swap n n)) := by
        rw [← D.tensor_id]; exact D.tensor_assoc (D.id n) (D.id m) (D.swap n n)
      have t2 := D.tensor_assoc (D.id (n + m)) (D.swap n n) (D.id m)
      rw [← t1, D.castHom_tensor_left, ← t2, D.toMonoProp.castHom_trans]
    have hB : D.toMonoProp.castHom (show (n + (m + n)) + (n + m) = (n + (m + (n + n))) + m by omega)
        (show (n + (n + m)) + (n + m) = (n + (n + (m + n))) + m by omega)
        (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id (n + m))) =
        D.tensor (D.tensor (D.id n)
          (D.toMonoProp.castHom (Nat.add_assoc m n n) (Nat.add_assoc n m n)
            (D.tensor (D.swap m n) (D.id n)))) (D.id m) := by
      have t1 : D.toMonoProp.castHom (Nat.add_assoc n (m + n) n) (Nat.add_assoc n (n + m) n)
          (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id n)) =
          D.tensor (D.id n) (D.tensor (D.swap m n) (D.id n)) :=
        D.tensor_assoc (D.id n) (D.swap m n) (D.id n)
      have t2 : D.toMonoProp.castHom (Nat.add_assoc (n + (m + n)) n m)
          (Nat.add_assoc (n + (n + m)) n m)
          (D.tensor (D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id n)) (D.id m)) =
          D.tensor (D.tensor (D.id n) (D.swap m n)) (D.id (n + m)) := by
        rw [← D.tensor_id]; exact D.tensor_assoc (D.tensor (D.id n) (D.swap m n)) (D.id n) (D.id m)
      rw [D.castHom_tensor_right, D.castHom_tensor_left, ← t1, D.castHom_tensor_left, ← t2,
        D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans]
    have hm' := congrArg (D.toMonoProp.castHom
      (show (n + (m + (n + n))) + m = ((n + m) + n) + (n + m) by omega)
      (show (n + (n + (m + n))) + m = (n + (n + m)) + (n + m) by omega)) hm
    rw [D.castHom_comp] at hm'
    have hR : D.toMonoProp.castHom
        (show (n + (m + (n + n))) + m = ((n + m) + n) + (n + m) by omega)
        (show (n + (n + (m + n))) + m = (n + (n + m)) + (n + m) by omega)
        (D.tensor (D.tensor (D.id n) (homCast (Nat.add_assoc m n n) rfl (D.swap (m + n) n)))
          (D.id m)) =
        D.toMonoProp.castHom (show (n + ((m + n) + n)) + m = ((n + m) + n) + (n + m) by omega)
          (show (n + (n + (m + n))) + m = (n + (n + m)) + (n + m) by omega)
          (D.tensor (D.tensor (D.id n) (D.swap (m + n) n)) (D.id m)) := by
      change D.toMonoProp.castHom _ _
        (D.tensor (D.tensor (D.id n) (D.toMonoProp.castHom _ _ (D.swap (m + n) n))) (D.id m)) = _
      rw [D.castHom_tensor_right, D.castHom_tensor_left, D.toMonoProp.castHom_trans]
    rw [hR, ← hA, ← hB, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans] at hm'
    exact (comp_castHom_reassoc _ _ _ _ _ _ _ _).trans hm'
  -- Rewrite C: slide `H` past `swap (m + n) n` via `swap_natural H (id n)`!
  have h346 : D.comp
      (D.tensor (D.toMonoProp.castHom rfl (Nat.add_assoc n m n).symm
        (D.tensor (D.id n) H)) (D.id (n + m)))
      (D.toMonoProp.castHom (show (n + ((m + n) + n)) + m = ((n + m) + n) + (n + m) by omega)
        (show (n + (n + (m + n))) + m = (n + (n + m)) + (n + m) by omega)
        (D.tensor (D.tensor (D.id n) (D.swap (m + n) n)) (D.id m))) =
      D.comp
        (D.toMonoProp.castHom (show (n + ((n + m) + n)) + m = (n + (n + m)) + (n + m) by omega)
          (show (n + (n + (n + m))) + m = (n + (n + (n + m))) + m by omega)
          (D.tensor (D.tensor (D.id n) (D.swap (n + m) n)) (D.id m)))
        (D.toMonoProp.castHom (show ((n + n) + (n + m)) + m = (n + (n + (n + m))) + m by omega)
          (show ((n + n) + (m + n)) + m = (n + (n + m)) + (n + m) by omega)
          (D.tensor (D.tensor (D.id (n + n)) H) (D.id m))) := by
    have hn := D.swap_natural H (D.id n)
    have hn' := congrArg (fun x ↦ D.tensor (D.tensor (D.id n) x) (D.id m)) hn
    rw [htc, htc] at hn'
    have hA : D.toMonoProp.castHom
        (show (n + (n + m)) + (n + m) = (n + ((n + m) + n)) + m by omega)
        (show ((n + m) + n) + (n + m) = (n + ((m + n) + n)) + m by omega)
        (D.tensor (D.toMonoProp.castHom rfl (Nat.add_assoc n m n).symm
          (D.tensor (D.id n) H)) (D.id (n + m))) =
        D.tensor (D.tensor (D.id n) (D.tensor H (D.id n))) (D.id m) := by
      have t1 := D.tensor_assoc (D.id n) H (D.id n)
      have t2 : D.toMonoProp.castHom (Nat.add_assoc (n + (n + m)) n m)
          (Nat.add_assoc (n + (m + n)) n m)
          (D.tensor (D.tensor (D.tensor (D.id n) H) (D.id n)) (D.id m)) =
          D.tensor (D.tensor (D.id n) H) (D.id (n + m)) := by
        rw [← D.tensor_id]; exact D.tensor_assoc (D.tensor (D.id n) H) (D.id n) (D.id m)
      rw [D.castHom_tensor_left, D.toMonoProp.castHom_trans, ← t2,
        ← congrArg (fun x ↦ D.tensor x (D.id m)) t1, D.castHom_tensor_left,
        D.toMonoProp.castHom_trans]
    have hB : D.toMonoProp.castHom
        (show ((n + n) + (n + m)) + m = (n + (n + (n + m))) + m by omega)
        (show ((n + n) + (m + n)) + m = (n + (n + (m + n))) + m by omega)
        (D.tensor (D.tensor (D.id (n + n)) H) (D.id m)) =
        D.tensor (D.tensor (D.id n) (D.tensor (D.id n) H)) (D.id m) := by
      have t1 : D.toMonoProp.castHom (Nat.add_assoc n n (n + m)) (Nat.add_assoc n n (m + n))
          (D.tensor (D.id (n + n)) H) = D.tensor (D.id n) (D.tensor (D.id n) H) := by
        rw [← D.tensor_id]; exact D.tensor_assoc (D.id n) (D.id n) H
      rw [← congrArg (fun x ↦ D.tensor x (D.id m)) t1, D.castHom_tensor_left]
    have hn'' := congrArg (D.toMonoProp.castHom
      (show (n + ((n + m) + n)) + m = (n + (n + m)) + (n + m) by omega)
      (show (n + (n + (m + n))) + m = (n + (n + m)) + (n + m) by omega)) hn'
    rw [D.castHom_comp, D.castHom_comp] at hn''
    rw [← hA, ← hB, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans] at hn''
    rw [← D.toMonoProp.castHom_rfl (D.tensor _ (D.id (n + m)))]
    exact (comp_castHom_reassoc _ _ _ _ _ _ _ _).trans
      (hn''.trans (comp_castHom_reassoc _ _ _ _ _ _ _ _))
  -- Rewrite D: cancel Layer 2 (`id (n + n) ⊗ (swap n m ⊗ id m)`) with `swap (n + m) n`
  -- via `swap_add_left n m n` to get `((id n ⊗ swap n n) ⊗ id (m + m))`, then absorb into `cup n`!
  have h23 : D.comp
      (D.toMonoProp.castHom rfl (show (n + n) + ((m + n) + m) = (n + (n + m)) + (n + m) by omega)
        (D.tensor (D.id (n + n)) (D.tensor (D.swap n m) (D.id m))))
      (D.toMonoProp.castHom (show (n + ((n + m) + n)) + m = (n + (n + m)) + (n + m) by omega)
        (show (n + (n + (n + m))) + m = (n + (n + (n + m))) + m by omega)
        (D.tensor (D.tensor (D.id n) (D.swap (n + m) n)) (D.id m))) =
      D.toMonoProp.castHom (show (n + (n + n)) + (m + m) = (n + n) + ((n + m) + m) by omega)
        (show (n + (n + n)) + (m + m) = (n + (n + (n + m))) + m by omega)
        (D.tensor (D.tensor (D.id n) (D.swap n n)) (D.id (m + m))) := by
    have hcan : D.comp (D.tensor (D.id n) (D.swap n m))
        (D.toMonoProp.castHom (Nat.add_assoc n m n) rfl (D.swap (n + m) n)) =
        D.toMonoProp.castHom (Nat.add_assoc n n m) (Nat.add_assoc n n m)
          (D.tensor (D.swap n n) (D.id m)) := by
      have hsl := D.swap_add_left n m n
      have hc := congrArg (D.comp (D.tensor (D.id n) (D.swap n m))) hsl
      rw [← D.comp_assoc, D.tensor_comp, D.id_comp, D.swap_swap, D.tensor_id, D.id_comp] at hc
      exact hc.symm
    have hcan' := congrArg (fun x ↦ D.tensor (D.tensor (D.id n) x) (D.id m)) hcan
    rw [htc] at hcan'
    have hA : D.toMonoProp.castHom
        (show (n + n) + ((n + m) + m) = (n + (n + (n + m))) + m by omega)
        (show (n + n) + ((m + n) + m) = (n + (n + (m + n))) + m by omega)
        (D.tensor (D.id (n + n)) (D.tensor (D.swap n m) (D.id m))) =
        D.tensor (D.tensor (D.id n) (D.tensor (D.id n) (D.swap n m))) (D.id m) := by
      have t1 : D.toMonoProp.castHom (Nat.add_assoc n n (n + m)) (Nat.add_assoc n n (m + n))
          (D.tensor (D.id (n + n)) (D.swap n m)) =
          D.tensor (D.id n) (D.tensor (D.id n) (D.swap n m)) := by
        rw [← D.tensor_id]; exact D.tensor_assoc (D.id n) (D.id n) (D.swap n m)
      have t2 := D.tensor_assoc (D.id (n + n)) (D.swap n m) (D.id m)
      rw [← t2, ← congrArg (fun x ↦ D.tensor x (D.id m)) t1, D.castHom_tensor_left,
        D.toMonoProp.castHom_trans]
    have hB : D.toMonoProp.castHom
        (show (n + (n + n)) + (m + m) = (n + (n + (n + m))) + m by omega)
        (show (n + (n + n)) + (m + m) = (n + (n + (n + m))) + m by omega)
        (D.tensor (D.tensor (D.id n) (D.swap n n)) (D.id (m + m))) =
        D.tensor (D.tensor (D.id n)
          (D.toMonoProp.castHom (Nat.add_assoc n n m) (Nat.add_assoc n n m)
            (D.tensor (D.swap n n) (D.id m)))) (D.id m) := by
      have t1 := D.tensor_assoc (D.id n) (D.swap n n) (D.id m)
      have t2 : D.toMonoProp.castHom (Nat.add_assoc (n + (n + n)) m m)
          (Nat.add_assoc (n + (n + n)) m m)
          (D.tensor (D.tensor (D.tensor (D.id n) (D.swap n n)) (D.id m)) (D.id m)) =
          D.tensor (D.tensor (D.id n) (D.swap n n)) (D.id (m + m)) := by
        rw [← D.tensor_id]; exact D.tensor_assoc (D.tensor (D.id n) (D.swap n n)) (D.id m) (D.id m)
      rw [D.castHom_tensor_right, D.castHom_tensor_left, ← t1, D.castHom_tensor_left, ← t2,
        D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans]
    have hcan'' := congrArg (D.toMonoProp.castHom
      (show (n + (n + (n + m))) + m = (n + n) + ((n + m) + m) by omega)
      (show (n + (n + (n + m))) + m = (n + (n + (n + m))) + m by omega)) hcan'
    rw [D.castHom_comp, D.castHom_tensor_right, D.castHom_tensor_left,
      D.toMonoProp.castHom_trans] at hcan''
    rw [← hA, ← hB, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans] at hcan''
    exact (comp_castHom_reassoc _ _ _ _ _ _ _ _).trans hcan''
  have habsorb : D.comp
      (D.toMonoProp.castHom (Nat.add_zero n)
        (show n + ((n + n) + (m + m)) = (n + n) + ((n + m) + m) by omega)
        (D.tensor (D.id n) (D.tensor (D.cup n) (D.cup m))))
      (D.toMonoProp.castHom (show (n + (n + n)) + (m + m) = (n + n) + ((n + m) + m) by omega)
        (show (n + (n + n)) + (m + m) = (n + (n + (n + m))) + m by omega)
        (D.tensor (D.tensor (D.id n) (D.swap n n)) (D.id (m + m)))) =
      D.toMonoProp.castHom (Nat.add_zero n)
        (show n + ((n + n) + (m + m)) = (n + (n + (n + m))) + m by omega)
        (D.tensor (D.id n) (D.tensor (D.cup n) (D.cup m))) := by
    have hcs : D.comp (D.tensor (D.id n) (D.tensor (D.cup n) (D.cup m)))
        (D.tensor (D.id n) (D.tensor (D.swap n n) (D.id (m + m)))) =
        D.tensor (D.id n) (D.tensor (D.cup n) (D.cup m)) := by
      rw [D.tensor_comp, D.tensor_comp, D.id_comp, D.cup_swap, D.comp_id]
    have ht := D.tensor_assoc (D.id n) (D.swap n n) (D.id (m + m))
    rw [← ht] at hcs
    have hcs' := congrArg (D.toMonoProp.castHom (Nat.add_zero n)
      (show n + ((n + n) + (m + m)) = (n + (n + (n + m))) + m by omega)) hcs
    rw [D.castHom_comp, D.toMonoProp.castHom_trans] at hcs'
    exact (comp_castHom_reassoc _ _ _ _ _ _ _ _).trans hcs'
  -- Assemble Rewrites A, B, C, D!
  simp only [D.comp_assoc]
  rw [← D.comp_assoc (D.toMonoProp.castHom _ _ (D.tensor (D.id (n +
    m)) (D.tensor (D.id n) (D.swap n m)))),
    h56]
  simp only [D.comp_assoc]
  rw [← D.comp_assoc (D.toMonoProp.castHom _ _ (D.tensor (D.id (n +
    m)) (D.tensor (D.swap n n) (D.id m)))),
    h46]
  rw [← D.comp_assoc (D.tensor (D.toMonoProp.castHom _ _ (D.tensor (D.id n) H)) (D.id (n + m))),
    h346]
  simp only [D.comp_assoc]
  rw [← D.comp_assoc (D.toMonoProp.castHom rfl _ (D.tensor (D.id (n +
    n)) (D.tensor (D.swap n m) (D.id m)))),
    h23]
  rw [← D.comp_assoc (D.toMonoProp.castHom (Nat.add_zero n) _
      (D.tensor (D.id n) (D.tensor (D.cup n) (D.cup m)))),
    habsorb]
  -- Final step: Factor out `cap n` on the first `n + n` wires and cancel `snake_left n`!
  set K : D.Hom ((n + m) + m) n :=
    D.comp (D.tensor H (D.id m))
      (D.comp (D.toMonoProp.castHom (Nat.add_assoc m n m).symm (Nat.add_assoc m m n).symm
        (D.tensor (D.id m) (D.swap n m)))
        (D.toMonoProp.castHom rfl (Nat.zero_add n) (D.tensor (D.cap m) (D.id n))))
  have htail : D.comp
      (D.toMonoProp.castHom (show ((n + n) + (n + m)) + m = (n + (n + (n + m))) + m by omega)
        (show ((n + n) + (m + n)) + m = (n + (n + m)) + (n + m) by omega)
        (D.tensor (D.tensor (D.id (n + n)) H) (D.id m)))
      (D.comp
        (D.toMonoProp.castHom rfl (show (n + (n + m)) + (m + n) = ((n + n) + (m + m)) + n by omega)
          (D.tensor (D.id (n + (n + m))) (D.swap n m)))
        (D.toMonoProp.castHom rfl (show (0 + 0) + n = n by omega)
          (D.tensor (D.tensor (D.cap n) (D.cap m)) (D.id n)))) =
      D.toMonoProp.castHom (show (n + n) + ((n + m) + m) = (n + (n + (n + m))) + m by omega)
        (Nat.zero_add n) (D.tensor (D.cap n) K) := by
    have hp1 : D.toMonoProp.castHom (show ((n + n) + (n + m)) + m =
      (n + n) + ((n + m) + m) by omega)
        (show ((n + n) + (m + n)) + m = (n + n) + ((m + n) + m) by omega)
        (D.tensor (D.tensor (D.id (n + n)) H) (D.id m)) =
        D.tensor (D.id (n + n)) (D.tensor H (D.id m)) := D.tensor_assoc _ _ _
    have hp2 : D.toMonoProp.castHom (show (n + (n + m)) + (n + m) =
      (n + n) + ((m + n) + m) by omega)
        (show (n + (n + m)) + (m + n) = (n + n) + ((m + m) + n) by omega)
        (D.tensor (D.id (n + (n + m))) (D.swap n m)) =
        D.tensor (D.id (n + n))
          (D.toMonoProp.castHom (Nat.add_assoc m n m).symm (Nat.add_assoc m m n).symm
            (D.tensor (D.id m) (D.swap n m))) := by
      have t1 : D.toMonoProp.castHom (Nat.add_assoc (n + n) m (n + m))
          (Nat.add_assoc (n + n) m (m + n))
          (D.tensor (D.id ((n + n) + m)) (D.swap n m)) =
          D.tensor (D.id (n + n)) (D.tensor (D.id m) (D.swap n m)) := by
        rw [← D.tensor_id]; exact D.tensor_assoc (D.id (n + n)) (D.id m) (D.swap n m)
      have hcast := D.castHom_id (Nat.add_assoc n n m)
      rw [D.castHom_tensor_right, ← t1, ← hcast, D.castHom_tensor_left,
        D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans]
    have hp3 : D.toMonoProp.castHom (show ((n + n) + (m + m)) + n =
      (n + n) + ((m + m) + n) by omega)
        (show (0 + 0) + n = 0 + n by omega)
        (D.tensor (D.tensor (D.cap n) (D.cap m)) (D.id n)) =
        D.tensor (D.cap n)
          (D.toMonoProp.castHom rfl (Nat.zero_add n) (D.tensor (D.cap m) (D.id n))) := by
      rw [D.castHom_tensor_right, ← D.tensor_assoc, D.toMonoProp.castHom_trans]
    have hstep := congrArg (D.toMonoProp.castHom
      (show (n + n) + ((n + m) + m) = (n + (n + (n + m))) + m by omega) (Nat.zero_add n))
      (show D.comp (D.tensor (D.id (n + n)) (D.tensor H (D.id m)))
        (D.comp (D.tensor (D.id (n + n))
            (D.toMonoProp.castHom (Nat.add_assoc m n m).symm (Nat.add_assoc m m n).symm
              (D.tensor (D.id m) (D.swap n m))))
          (D.tensor (D.cap n)
            (D.toMonoProp.castHom rfl (Nat.zero_add n) (D.tensor (D.cap m) (D.id n))))) =
        D.tensor (D.cap n) K by
        rw [D.tensor_comp, D.tensor_comp, D.id_comp, D.id_comp])
    rw [← hp1, ← hp2, ← hp3] at hstep
    rw [← hstep, D.castHom_comp, D.castHom_comp, D.toMonoProp.castHom_trans,
      D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans]
    have hre3 : ∀ {a a' b₁ b₂ M₁ M₂ c₁ c₂ N₁ N₂ d d' : ℕ}
        (ha : a = a') (hb₁ : b₁ = M₁) (hb₂ : b₂ = M₁) (hc₁ : c₁ = N₁) (hc₂ : c₂ = N₁)
        (hb₁' : b₁ = M₂) (hb₂' : b₂ = M₂) (hc₁' : c₁ = N₂) (hc₂' : c₂ = N₂) (hd : d = d')
        (p : D.Hom a b₁) (q : D.Hom b₂ c₁) (r : D.Hom c₂ d),
        D.comp (D.castHom ha hb₁ p) (D.comp (D.castHom hb₂ hc₁ q) (D.castHom hc₂ hd r)) =
          D.comp (D.castHom ha hb₁' p) (D.comp (D.castHom hb₂' hc₁' q) (D.castHom hc₂' hd r)) := by
      intro _ _ _ _ M₁ M₂ _ _ N₁ N₂ _ _ _ hb₁ _ hc₁ _ hb₁' _ hc₁' _ _ _ _ _
      have hM : M₁ = M₂ := hb₁.symm.trans hb₁'
      have hN : N₁ = N₂ := hc₁.symm.trans hc₁'
      subst hM; subst hN; rfl
    exact hre3 _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [htail]
  -- Now cancel `(id n ⊗ (cup n ⊗ cup m)) ≫ (cap n ⊗ K) = (id n ⊗ cup m) ≫ K` using `snake_left n`!
  have hL : D.comp
      (D.toMonoProp.castHom (Nat.add_zero n)
        (show n + ((n + n) + (m + m)) = (n + (n + (n + m))) + m by omega)
        (D.tensor (D.id n) (D.tensor (D.cup n) (D.cup m))))
      (D.toMonoProp.castHom (show (n + n) + ((n + m) + m) = (n + (n + (n + m))) + m by omega)
        (Nat.zero_add n) (D.tensor (D.cap n) K)) =
      D.comp
        (D.toMonoProp.castHom (Nat.add_zero n) (Nat.add_assoc n m m).symm
          (D.tensor (D.id n) (D.cup m))) K := by
    have hfactor : D.tensor (D.cap n) K =
        D.comp (D.tensor (D.cap n) (D.id ((n + m) + m))) (D.tensor (D.id 0) K) := by
      rw [D.tensor_comp, D.comp_id, D.id_comp]
    have hzeroK : D.tensor (D.id 0) K =
        D.toMonoProp.castHom (Nat.zero_add ((n + m) + m)).symm (Nat.zero_add n).symm K := by
      have h0 : D.toMonoProp.castHom (Nat.zero_add ((n + m) + m)) (Nat.zero_add n)
          (D.tensor (D.id 0) K) = K := D.zero_tensor K
      have h1 := congrArg (D.toMonoProp.castHom (Nat.zero_add _).symm (Nat.zero_add _).symm) h0
      rw [D.toMonoProp.castHom_trans, D.toMonoProp.castHom_rfl] at h1
      exact h1
    have hleft1 : D.toMonoProp.castHom (Nat.add_zero n)
        (show n + ((n + n) + (m + m)) = ((n + n) + n) + (m + m) by omega)
        (D.tensor (D.id n) (D.tensor (D.cup n) (D.cup m))) =
        D.toMonoProp.castHom (Nat.add_zero n) rfl
          (D.tensor (D.toMonoProp.castHom (Nat.add_zero n) (Nat.add_assoc n n n).symm
            (D.tensor (D.id n) (D.cup n))) (D.cup m)) := by
      rw [D.castHom_tensor_left, D.toMonoProp.castHom_trans, ← D.tensor_assoc,
        D.toMonoProp.castHom_trans]
    have hmid1 : D.toMonoProp.castHom
        (show (n + n) + ((n + m) + m) = ((n + n) + n) + (m + m) by omega)
        (show 0 + ((n + m) + m) = n + (m + m) by omega)
        (D.tensor (D.cap n) (D.id ((n + m) + m))) =
        D.toMonoProp.castHom rfl rfl
          (D.tensor (D.toMonoProp.castHom rfl (Nat.zero_add n) (D.tensor (D.cap n) (D.id n)))
            (D.id (m + m))) := by
      rw [D.castHom_tensor_left, D.toMonoProp.castHom_trans]
      have t1 : D.toMonoProp.castHom (Nat.add_assoc (n + n) n (m + m))
          (Nat.add_assoc 0 n (m + m))
          (D.tensor (D.tensor (D.cap n) (D.id n)) (D.id (m + m))) =
          D.tensor (D.cap n) (D.id (n + (m + m))) := by
        rw [← D.tensor_id n (m + m)]; exact D.tensor_assoc (D.cap n) (D.id n) (D.id (m + m))
      have hcast := D.castHom_id (Nat.add_assoc n m m).symm
      rw [← hcast, D.castHom_tensor_right, ← t1, D.toMonoProp.castHom_trans,
        D.toMonoProp.castHom_trans]
    have hstep1 : D.toMonoProp.castHom
        (show (n + n) + ((n + m) + m) = (n + (n + (n + m))) + m by omega)
        (Nat.zero_add n) (D.tensor (D.cap n) K) =
        D.comp
          (D.toMonoProp.castHom
            (show (n + n) + ((n + m) + m) = (n + (n + (n + m))) + m by omega)
            (show 0 + ((n + m) + m) = n + (m + m) by omega)
            (D.tensor (D.cap n) (D.id ((n + m) + m))))
          (D.toMonoProp.castHom (Nat.add_assoc n m m) rfl K) := by
      rw [hfactor, hzeroK, D.castHom_comp, D.toMonoProp.castHom_trans]
      exact comp_castHom_reassoc _ _ _ _ _ _ _ _
    rw [hstep1, ← D.comp_assoc]
    have hc : D.comp
        (D.toMonoProp.castHom (Nat.add_zero n)
          (show n + ((n + n) + (m + m)) = (n + (n + (n + m))) + m by omega)
          (D.tensor (D.id n) (D.tensor (D.cup n) (D.cup m))))
        (D.toMonoProp.castHom
          (show (n + n) + ((n + m) + m) = (n + (n + (n + m))) + m by omega)
          (show 0 + ((n + m) + m) = n + (m + m) by omega)
          (D.tensor (D.cap n) (D.id ((n + m) + m)))) =
        D.toMonoProp.castHom (Nat.add_zero n) rfl (D.tensor (D.id n) (D.cup m)) := by
      refine (comp_castHom_reassoc (Nat.add_zero n) _ _
        (show n + ((n + n) + (m + m)) = ((n + n) + n) + (m + m) by omega)
        (show (n + n) + ((n + m) + m) = ((n + n) + n) + (m + m) by omega)
        _ _ _).trans ?_
      rw [hleft1, hmid1, D.toMonoProp.castHom_comp_castHom, D.tensor_comp, D.snake_left n,
        D.comp_id]
    rw [hc]
    conv_rhs => rw [← D.toMonoProp.castHom_rfl K]
    exact comp_castHom_reassoc _ _ _ _ _ _ _ _
  exact hL

/-- **Lemma 3 (Iteration, `main.tex:203-210`, `680-702`)**: Given any endomorphism `f : a → a`
in a compact-closed scalable prop `S D` and any `k : ℕ`, the feedback iteration diagram
`iterHom D k f` equals `[f]^(k + 1)`. -/
theorem iteration_lemma (D : CompactMonoProp.{u}) (k : ℕ) {a : ScalableObj}
    (f : ScalableHom D.toMonoProp a a) :
    iterHom D k f = ScalableHom.pow (boxHom f) (k + 1) := by
  induction k with
  | zero =>
    -- Base case `k = 0` (`main.tex:690-694`, `iter2 = iter3 = iter4 = iter1`)
    apply strip_injective
    rw [iterHom, strip_feedbackTrace, ScalableHom.pow_one]
    have hfb : (feedbackObj 0 a).size = 0 := by simp
    have htr0 : ∀ (p : ℕ) (hp : p = 0) (g : D.Hom (a.box.size + p) (p + a.box.size)),
        feedbackTraceD D g =
          D.toMonoProp.castHom (by rw [hp, Nat.add_zero]) (by rw [hp, Nat.zero_add]) g := by
      intro p hp g; subst hp; exact feedbackTraceD_zero D g
    rw [htr0 _ hfb]
    have hth1 : ∀ (k : ℕ+) (hk : k = 1),
        ScalableHom.strip (thickenHom k (boxHom f)) =
          D.toMonoProp.castHom (by subst hk; simp) (by subst hk; simp)
            (ScalableHom.strip (boxHom f)) := by
      intro k hk; subst hk; rw [thickenHom_one, ScalableHom.strip_cast]
    simp only [ScalableHom.strip_comp, strip_rewireHom]
    have h01 : (0 : ℕ).succPNat = 1 := PNat.eq rfl
    rw [hth1 (0 : ℕ).succPNat h01, D.toMonoProp.castHom_comp_id_right,
      D.toMonoProp.comp_castHom_mid, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans,
      D.id_comp, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_rfl]
  | succ l ih =>
    -- Inductive step `k = l + 1` (`main.tex:696-700`, `iter5 = ... = iter10`)
    rw [ScalableHom.pow_succ, ← ih]
    apply strip_injective
    rw [ScalableHom.strip_comp, iterHom, iterHom, strip_feedbackTrace, strip_feedbackTrace]
    set n := a.box.size
    set m := (feedbackObj l a).size
    have hfb : (feedbackObj (l + 1) a).size = n + m := by
      simp only [n, m, size_feedbackObj, ScalableObj.size_box]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    -- Show the body of `iterHom D (l + 1) f` strips to `boxHom f ⊗ body_l`
    have hsz_th : a.box.size + (a.box.thicken l.succPNat).size =
        (a.box.thicken (l + 1).succPNat).size := by
      simp only [ScalableObj.size_thicken]
      change a.box.size + (l + 1) * a.box.size = (l + 2) * a.box.size
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have hth_split : ScalableHom.strip (thickenHom (l + 1).succPNat (boxHom f)) =
        D.toMonoProp.castHom hsz_th hsz_th
          (D.tensor (ScalableHom.strip (boxHom f))
            (ScalableHom.strip (thickenHom l.succPNat (boxHom f)))) := by
      cases ha : a.size with
      | zero =>
        have habox : a.box = ScalableObj.unit := (ScalableObj.box_eq_unit_iff a).mpr ha
        rw [strip_thickenHom, strip_thickenHom]
        have hbox0 : ∀ (x : ScalableObj) (hx : x = ScalableObj.unit)
            (g : ScalableHom D.toMonoProp x x),
            D.toMonoProp.thickenD (l + 1).succPNat x x (ScalableHom.strip g) =
              D.toMonoProp.castHom
                (by subst hx
                    rw [ScalableObj.size_thicken, ScalableObj.size_thicken, ScalableObj.size_unit,
                      Nat.mul_zero, Nat.mul_zero])
                (by subst hx
                    rw [ScalableObj.size_thicken, ScalableObj.size_thicken, ScalableObj.size_unit,
                      Nat.mul_zero, Nat.mul_zero])
                (D.tensor (ScalableHom.strip g)
                  (D.toMonoProp.thickenD l.succPNat x x (ScalableHom.strip g))) := by
          intro x hx g; subst hx
          have hs0 : ScalableObj.unit.size = 0 := ScalableObj.size_unit
          have hst_l : (ScalableObj.unit.thicken l.succPNat).size = 0 := by
            rw [ScalableObj.size_thicken, hs0, Nat.mul_zero]
          have hst_1l : (ScalableObj.unit.thicken (1 + l.succPNat)).size = 0 := by
            rw [ScalableObj.size_thicken, hs0, Nat.mul_zero]
          have hst_l1 : (ScalableObj.unit.thicken (l + 1).succPNat).size = 0 := by
            rw [ScalableObj.size_thicken, hs0, Nat.mul_zero]
          rw [D.toMonoProp.thickenD_eq_thickenDNat, D.toMonoProp.thickenD_eq_thickenDNat]
          have hthl_rhs : D.toMonoProp.castHom
                (congrArg (fun k ↦ (ScalableObj.unit.thicken k).size) (succPNat_natPred l.succPNat))
                (congrArg (fun k ↦ (ScalableObj.unit.thicken k).size) (succPNat_natPred l.succPNat))
                (D.toMonoProp.thickenDNat l.succPNat.natPred ScalableObj.unit ScalableObj.unit
                  g.strip) =
              D.toMonoProp.castHom rfl rfl
                (D.toMonoProp.thickenDNat l ScalableObj.unit ScalableObj.unit g.strip) := rfl
          have hthl1_lhs : D.toMonoProp.castHom
                (congrArg (fun k ↦ (ScalableObj.unit.thicken k).size)
                  (succPNat_natPred (l + 1).succPNat))
                (congrArg (fun k ↦ (ScalableObj.unit.thicken k).size)
                  (succPNat_natPred (l + 1).succPNat))
                (D.toMonoProp.thickenDNat (l + 1).succPNat.natPred ScalableObj.unit ScalableObj.unit
                  g.strip) =
              D.toMonoProp.thickenDNat (l + 1) ScalableObj.unit ScalableObj.unit g.strip := rfl
          have hstep := D.toMonoProp.thickenDNat_succ l ScalableObj.unit ScalableObj.unit g.strip
          have hun0 : D.uninterleaveD l.succPNat ScalableObj.unit =
              D.toMonoProp.castHom hst_1l.symm (by rw [hs0, hst_l]) (D.id 0) := by
            change D.uninterleaveD l.succPNat ⟨[]⟩ = _; rw [D.uninterleaveD_nil]
            exact (D.toMonoProp.castHom_rfl _).symm
          have hin0 : D.interleaveD l.succPNat ScalableObj.unit =
              D.toMonoProp.castHom (by rw [hs0, hst_l]) hst_1l.symm (D.id 0) := by
            change D.interleaveD l.succPNat ⟨[]⟩ = _; rw [D.interleaveD_nil]
            exact (D.toMonoProp.castHom_rfl _).symm
          have hun0' : D.toMonoProp.castHom hst_1l.symm (by rw [hs0, hst_l]) (D.id 0) =
              D.toMonoProp.castHom (by rw [hst_1l, hs0, hst_l]) rfl
                (D.id (ScalableObj.unit.size + (ScalableObj.unit.thicken l.succPNat).size)) :=
            D.toMonoProp.castHom_id_eq _ _ _ rfl
          have hin0' : D.toMonoProp.castHom (by rw [hs0, hst_l]) hst_1l.symm (D.id 0) =
              D.toMonoProp.castHom rfl (by rw [hst_1l, hs0, hst_l])
                (D.id (ScalableObj.unit.size + (ScalableObj.unit.thicken l.succPNat).size)) :=
            D.toMonoProp.castHom_id_eq _ _ rfl _
          rw [hthl1_lhs, hthl_rhs, D.toMonoProp.castHom_rfl, hstep, hun0, hin0, hun0', hin0',
            D.toMonoProp.castHom_comp_id_right, D.toMonoProp.castHom_comp_id_left,
            D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans]
        exact hbox0 a.box habox (boxHom f)
      | succ r =>
        have habox : a.box = ScalableObj.wire r.succPNat :=
          ScalableObj.box_eq_wire_of_size_succ ha
        have h1 := thickenHom_wire_succ l.succPNat
          (ScalableHom.cast habox habox (boxHom f))
        have h1s := congrArg ScalableHom.strip h1
        have hcast_th : ∀ (x y : ScalableObj) (hx : x = y) (g : ScalableHom D.toMonoProp x x)
            (k : ℕ+), ScalableHom.strip (thickenHom k (ScalableHom.cast hx hx g)) =
              D.toMonoProp.castHom (congrArg (fun z ↦ (z.thicken k).size) hx)
                (congrArg (fun z ↦ (z.thicken k).size) hx)
                (ScalableHom.strip (thickenHom k g)) := by
          intro x y hx g k; subst hx; simp [ScalableHom.cast_rfl]
        simp only [ScalableHom.strip_comp, ScalableHom.strip_tensor, ScalableHom.strip_cast,
          strip_rewireHom] at h1s
        rw [hcast_th _ _ habox (boxHom f) (1 + l.succPNat),
          hcast_th _ _ habox (boxHom f) l.succPNat] at h1s
        rw [D.toMonoProp.castHom_comp_id_right, D.toMonoProp.comp_castHom_mid,
          D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans,
          D.id_comp, D.toMonoProp.castHom_tensor, D.toMonoProp.castHom_trans] at h1s
        have h1s' := congrArg (D.toMonoProp.castHom
          (congrArg (fun z ↦ (z.thicken (1 + l.succPNat)).size) habox.symm)
          (congrArg (fun z ↦ (z.thicken (1 + l.succPNat)).size) habox.symm)) h1s
        rw [D.toMonoProp.castHom_trans, D.toMonoProp.castHom_rfl,
          D.toMonoProp.castHom_trans] at h1s'
        have hkp_eq : ∀ k₁ k₂ (hk : k₁ = k₂),
            ScalableHom.strip (thickenHom k₁ (boxHom f)) =
              D.toMonoProp.castHom
                (congrArg (fun k ↦ (a.box.thicken k).size) hk.symm)
                (congrArg (fun k ↦ (a.box.thicken k).size) hk.symm)
                (ScalableHom.strip (thickenHom k₂ (boxHom f))) := by
          intro k₁ k₂ hk; subst hk; rfl
        rw [hkp_eq (l + 1).succPNat (1 + l.succPNat) (succPNat_add_one l), h1s',
          D.toMonoProp.castHom_trans]
    -- Transport `feedbackTraceD` along `hfb : (feedbackObj (l + 1) a).size = n + m`
    have hfb_cast : ∀ (p q : ℕ) (hp : p = q) (g : D.Hom (n + p) (p + n)),
        feedbackTraceD D g =
          feedbackTraceD D
            (D.toMonoProp.castHom (congrArg (n + ·) hp) (congrArg (· + n) hp) g) := by
      intro p q hp g; subst hp; rfl
    rw [hfb_cast _ (n + m) hfb]
    have hbody_eq :
        ∀ (h1 : (a.box.tensor (feedbackObj (l + 1) a)).size = (a.box.thicken (l + 1).succPNat).size)
          (h2 : (a.box.thicken (l + 1).succPNat).size = ((feedbackObj (l + 1) a).tensor a.box).size)
          (h3 : (a.box.tensor (feedbackObj l a)).size = (a.box.thicken l.succPNat).size)
          (h4 : (a.box.thicken l.succPNat).size = ((feedbackObj l a).tensor a.box).size),
        D.toMonoProp.castHom (congrArg (n + ·) hfb) (congrArg (· + n) hfb)
          (D.toMonoProp.castHom (ScalableObj.size_tensor a.box (feedbackObj (l + 1) a))
            (ScalableObj.size_tensor (feedbackObj (l + 1) a) a.box)
            (ScalableHom.strip (ScalableHom.comp (rewireHom D.toMonoProp _ _ h1)
              (ScalableHom.comp (thickenHom (l + 1).succPNat (boxHom f))
                (rewireHom D.toMonoProp _ _ h2))))) =
        D.toMonoProp.castHom rfl (Nat.add_assoc n m n).symm
          (D.tensor (ScalableHom.strip (boxHom f))
            (D.toMonoProp.castHom (ScalableObj.size_tensor a.box (feedbackObj l a))
              (ScalableObj.size_tensor (feedbackObj l a) a.box)
              (ScalableHom.strip (ScalableHom.comp (rewireHom D.toMonoProp _ _ h3)
                (ScalableHom.comp (thickenHom l.succPNat (boxHom f))
                  (rewireHom D.toMonoProp _ _ h4)))))) := by
      intro h1 h2 h3 h4
      simp only [ScalableHom.strip_comp, strip_rewireHom, hth_split]
      rw [D.toMonoProp.castHom_comp_id_right, D.toMonoProp.comp_castHom_mid,
        D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans,
        D.id_comp, D.toMonoProp.castHom_trans, D.toMonoProp.castHom_trans,
        D.toMonoProp.castHom_comp_id_right, D.toMonoProp.comp_castHom_mid,
        D.toMonoProp.castHom_trans, D.id_comp, D.toMonoProp.castHom_trans,
        D.toMonoProp.castHom_tensor_right, D.toMonoProp.castHom_trans]
    rw [hbody_eq]
    exact feedbackTraceD_yank D (ScalableHom.strip (boxHom f)) _

end Compact


end Papers.arxiv_2104_01043
