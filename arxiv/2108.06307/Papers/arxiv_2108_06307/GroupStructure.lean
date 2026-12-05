module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Carlisle, Kyle Hammer, Robert
   Hingtgen, Gabriel Martins, "Skateboard Tricks and Topological Flips", arXiv:2108.06307 (v1),
   https://arxiv.org/abs/2108.06307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06307.Framework
public import Papers.arxiv_2108_06307.Lifting
public import Papers.arxiv_2108_06307.Quaternions

import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Group Structure on Homotopy Classes of Topological Flips

This module formalizes Section 7 (The Group Structure) and the group-isomorphism and
representative-table parts of Section 2 (Formal Framework) of
*Skateboard Tricks and Topological Flips* (`arXiv:2108.06307v1`), together with the kickflip order
relations used in Section 8, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_06307.TopologicalFlip.shiftO`,
  `Papers.arxiv_2108_06307.TopologicalFlip.mul`,
  `Papers.arxiv_2108_06307.TopologicalFlip.inv`: the $\mathcal{O}$-shifted curve
  $g_\mathcal{O}$, shifted concatenation $f \ast g$, and reversal-shift inverse on topological
  flips.
* `Papers.arxiv_2108_06307.instGroupTopologicalFlipClass`: the group structure on $[TF]$
  induced by shifted concatenation, verified directly from path homotopy in $\mathrm{SO}(3)$.
* `Papers.arxiv_2108_06307.not_normal_zpowers_flipO`: the subgroup $\langle \mathcal{O} \rangle$
  is not normal in $\mathrm{SO}(3)$.
* `Papers.arxiv_2108_06307.shoveIt_mul_shoveIt_eq_shoveIt360`,
  `Papers.arxiv_2108_06307.spreadShoveIt360`, `Papers.arxiv_2108_06307.spreadShoveIt`,
  `Papers.arxiv_2108_06307.homotopyShoveIt360MulShoveItTo540`,
  `Papers.arxiv_2108_06307.orderOf_mkClass_shoveIt`,
  `Papers.arxiv_2108_06307.mkClass_shoveIt_zpow`: explicit verification that $[S]^n = [S^n]$
  and $\mathrm{ord}([S]) = 4$.
* `Papers.arxiv_2108_06307.Lambda`,
  `Papers.arxiv_2108_06307.zpowersKUnitMulEquivZMod4`,
  `Papers.arxiv_2108_06307.topologicalFlipClassMulEquivZMod4`,
  `Papers.arxiv_2108_06307.four_tricks_theorem`: the group isomorphisms
  $\Lambda = \mathrm{ev}_1 \circ \lambda : [TF] \xrightarrow{\sim} \langle \mathbf{k} \rangle$
  and $[TF] \xrightarrow{\sim} \mathbb{Z}/4\mathbb{Z}$, together with the residue classes of all
  standard tricks and the kickflip order relations `mkClass_kickflip_sq` and
  `mkClass_kickflip_eq_inv`.

## Source correspondence

* Section 2 (``): `four_tricks_theorem`,
  `topologicalFlipClassMulEquivZMod4_ollie`, `topologicalFlipClassMulEquivZMod4_shoveIt`,
  `topologicalFlipClassMulEquivZMod4_shoveIt360`, `topologicalFlipClassMulEquivZMod4_shoveIt540`,
  `topologicalFlipClassMulEquivZMod4_kickflip`,
  `topologicalFlipClassMulEquivZMod4_varialKickflip`.
* Section 7 (``): `TopologicalFlip.shiftO`, `TopologicalFlip.mul`,
  `TopologicalFlip.inv`, `instGroupTopologicalFlipClass`, `not_normal_zpowers_flipO`,
  `shoveIt_mul_shoveIt_eq_shoveIt360`, `spreadShoveIt360`, `spreadShoveIt`,
  `homotopyShoveIt360MulShoveItTo540`, `Lambda`, `topologicalFlipClassMulEquivZMod4`.
* Section 8 (``): `mkClass_kickflip_sq`, `mkClass_kickflip_eq_inv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06307

noncomputable section

open Matrix Real Set Topology
open scoped unitInterval

/-! ### Shifted Curves, Concatenation Product, and Inversion on Topological Flips -/

namespace TopologicalFlip

private lemma mul_mem_one_or_flipO {A B : SO3}
    (hA : A = 1 ∨ A = flipO) (hB : B = 1 ∨ B = flipO) :
    A * B = 1 ∨ A * B = flipO := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp

private lemma inv_mem_one_or_flipO {A : SO3} (hA : A = 1 ∨ A = flipO) :
    A⁻¹ = 1 ∨ A⁻¹ = flipO := by
  rcases hA with rfl | rfl <;> simp

/-- Right-translate a topological flip $g$ by a fixed matrix $A \in \mathrm{SO}(3)$ as a path from
$A$ to $g(1) A$. -/
def shiftRightPath (g : TopologicalFlip) (A : SO3) : Path A (g 1 * A) :=
  (g.toPath.map (continuous_mul_const A)).cast (one_mul A).symm rfl

/-- Pointwise evaluation of `shiftRightPath`. -/
@[simp]
theorem shiftRightPath_apply (g : TopologicalFlip) (A : SO3) (t : unitInterval) :
    g.shiftRightPath A t = g t * A := rfl

/-- The $\mathcal{O}$-shifted curve $g_\mathcal{O}(t) = g(t) \cdot \mathcal{O}$ modeling a trick
$g$ performed with the board initially reversed by $180^\circ$ about the $z$-axis. -/
def shiftO (g : TopologicalFlip) : C(unitInterval, SO3) :=
  ⟨fun t ↦ g t * flipO, g.continuous.mul continuous_const⟩

/-- Pointwise evaluation of the $\mathcal{O}$-shifted curve `g.shiftO`. -/
@[simp]
theorem shiftO_apply (g : TopologicalFlip) (t : unitInterval) :
    g.shiftO t = g t * flipO := rfl

/-- View the $\mathcal{O}$-shifted curve $g_\mathcal{O}$ as a path in $\mathrm{SO}(3)$ from
$\mathcal{O}$ to $g(1) \mathcal{O}$. -/
def shiftOPath (g : TopologicalFlip) : Path flipO (g 1 * flipO) where
  toContinuousMap := g.shiftO
  source' := by simp
  target' := rfl

/-- Pointwise evaluation of the $\mathcal{O}$-shifted path `g.shiftOPath`. -/
@[simp]
theorem shiftOPath_apply (g : TopologicalFlip) (t : unitInterval) :
    g.shiftOPath t = g t * flipO := rfl

/-- The shifted concatenation product $f \ast g$ of two topological flips, traversing $f$ on
$[0, 1/2]$ and $t \mapsto g(2t - 1) f(1)$ on $[1/2, 1]$. -/
def mul (f g : TopologicalFlip) : TopologicalFlip where
  toContinuousMap := (f.toPath.trans (g.shiftRightPath (f 1))).toContinuousMap
  source' := (f.toPath.trans (g.shiftRightPath (f 1))).source
  target' := by
    change (f.toPath.trans (g.shiftRightPath (f 1))) 1 = 1 ∨
      (f.toPath.trans (g.shiftRightPath (f 1))) 1 = flipO
    rw [(f.toPath.trans (g.shiftRightPath (f 1))).target]
    exact mul_mem_one_or_flipO g.at_one f.at_one

/-- Terminal configuration of the product of two topological flips:
$(f \ast g)(1) = g(1) f(1)$. -/
@[simp]
theorem mul_target (f g : TopologicalFlip) : (f.mul g) 1 = g 1 * f 1 :=
  (f.toPath.trans (g.shiftRightPath (f 1))).target

/-- Evaluation of `f.mul g` on the first half $t \in [0, 1/2]$. -/
theorem mul_apply_le (f g : TopologicalFlip) {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (f.mul g) t = f ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ := by
  change (f.toPath.trans (g.shiftRightPath (f 1))) t = _
  rw [Path.trans_apply]
  split_ifs
  rfl

/-- Evaluation of `f.mul g` on the second half $t \in [1/2, 1]$. -/
theorem mul_apply_ge (f g : TopologicalFlip) {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    (f.mul g) t =
      g ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ * f 1 := by
  change (f.toPath.trans (g.shiftRightPath (f 1))) t = _
  rw [Path.trans_apply]
  split_ifs with h
  · have h1 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ :
        unitInterval) = 1 := by
      ext; simp only [Set.Icc.coe_one]; linarith
    have h2 : (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ :
        unitInterval) = 0 := by
      ext; simp only [Set.Icc.coe_zero]; linarith
    rw [h1, h2]
    simp
  · rfl

/-- When $f(1) = I_3$, `f.mul g` agrees pointwise with standard path concatenation $f \# g$. -/
theorem mul_apply_of_target_eq_one (f g : TopologicalFlip) (hf : f 1 = 1) (t : unitInterval) :
    (f.mul g) t = curveConcat (f.toPath.cast rfl hf.symm) g.toPath t := by
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [mul_apply_le f g ht, curveConcat_apply_le _ _ ht]
    rfl
  · rw [mul_apply_ge f g ht, curveConcat_apply_ge _ _ ht, hf, mul_one]
    rfl

/-- When $f(1) = \mathcal{O}$, `f.mul g` agrees pointwise with the shifted concatenation
$f \# g_\mathcal{O}$. -/
theorem mul_apply_of_target_eq_flipO (f g : TopologicalFlip) (hf : f 1 = flipO)
    (t : unitInterval) :
    (f.mul g) t = curveConcat (f.toPath.cast rfl hf.symm) g.shiftOPath t := by
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [mul_apply_le f g ht, curveConcat_apply_le _ _ ht]
    rfl
  · rw [mul_apply_ge f g ht, curveConcat_apply_ge _ _ ht, hf]
    rfl

/-- Concatenation $f \# g$ packaged as a `TopologicalFlip` when $f(1) = I_3$. -/
def concatOfTargetEqOne (f g : TopologicalFlip) (hf : f 1 = 1) : TopologicalFlip where
  toContinuousMap := (curveConcat (f.toPath.cast rfl hf.symm) g.toPath).toContinuousMap
  source' := (curveConcat (f.toPath.cast rfl hf.symm) g.toPath).source
  target' := by
    change (curveConcat (f.toPath.cast rfl hf.symm) g.toPath) 1 = 1 ∨
      (curveConcat (f.toPath.cast rfl hf.symm) g.toPath) 1 = flipO
    rw [(curveConcat (f.toPath.cast rfl hf.symm) g.toPath).target]
    exact g.at_one

/-- Shifted concatenation $f \# g_\mathcal{O}$ packaged as a `TopologicalFlip` when
$f(1) = \mathcal{O}$. -/
def concatShiftOOfTargetEqFlipO (f g : TopologicalFlip) (hf : f 1 = flipO) : TopologicalFlip where
  toContinuousMap := (curveConcat (f.toPath.cast rfl hf.symm) g.shiftOPath).toContinuousMap
  source' := (curveConcat (f.toPath.cast rfl hf.symm) g.shiftOPath).source
  target' := by
    change (curveConcat (f.toPath.cast rfl hf.symm) g.shiftOPath) 1 = 1 ∨
      (curveConcat (f.toPath.cast rfl hf.symm) g.shiftOPath) 1 = flipO
    rw [(curveConcat (f.toPath.cast rfl hf.symm) g.shiftOPath).target]
    exact mul_mem_one_or_flipO g.at_one (Or.inr rfl)

/-- The shifted-reversal inverse of a topological flip: $f^{-1}(t) = f(1 - t) f(1)^{-1}$. -/
def inv (f : TopologicalFlip) : TopologicalFlip where
  toContinuousMap :=
    ((f.toPath.symm.map (continuous_mul_const (f 1)⁻¹)).cast (mul_inv_cancel (f 1)).symm
      (one_mul (f 1)⁻¹).symm).toContinuousMap
  source' :=
    ((f.toPath.symm.map (continuous_mul_const (f 1)⁻¹)).cast (mul_inv_cancel (f 1)).symm
      (one_mul (f 1)⁻¹).symm).source
  target' := by
    change ((f.toPath.symm.map (continuous_mul_const (f 1)⁻¹)).cast (mul_inv_cancel (f 1)).symm
      (one_mul (f 1)⁻¹).symm) 1 = 1 ∨
      ((f.toPath.symm.map (continuous_mul_const (f 1)⁻¹)).cast (mul_inv_cancel (f 1)).symm
      (one_mul (f 1)⁻¹).symm) 1 = flipO
    rw [((f.toPath.symm.map (continuous_mul_const (f 1)⁻¹)).cast (mul_inv_cancel (f 1)).symm
      (one_mul (f 1)⁻¹).symm).target]
    exact inv_mem_one_or_flipO f.at_one

/-- Pointwise evaluation of the inverse topological flip `f.inv`. -/
@[simp]
theorem inv_apply (f : TopologicalFlip) (t : unitInterval) :
    f.inv t = f (unitInterval.symm t) * (f 1)⁻¹ := rfl

/-- Terminal configuration of the inverse topological flip: $f^{-1}(1) = f(1)^{-1}$. -/
theorem inv_target (f : TopologicalFlip) : f.inv 1 = (f 1)⁻¹ := by
  simp

/-! ### Path-Homotopy Verification of Group Axioms -/

private lemma homotopic_of_path_homotopic {R F : TopologicalFlip} {a : SO3}
    {p q : Path (1 : SO3) a} (hR : ∀ t, R t = p t) (hF : ∀ t, F t = q t)
    (h : p.Homotopic q) : R.Homotopic F := by
  rw [TopologicalFlip.homotopic_iff_homotopicRel]
  have h1 : R.toContinuousMap = p.toContinuousMap := by ext1 t; exact hR t
  have h2 : F.toContinuousMap = q.toContinuousMap := by ext1 t; exact hF t
  rw [h1, h2]
  exact h

private lemma path_homotopic_cast_eq {a b c d : SO3} {p q : Path a b}
    (h : p.Homotopic q) (ha : c = a) (hb : d = b) :
    (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst ha; subst hb; exact h

/-- Shifted concatenation respects homotopy of topological flips. -/
theorem Homotopic.mul {f₁ f₂ g₁ g₂ : TopologicalFlip}
    (hf : f₁.Homotopic f₂) (hg : g₁.Homotopic g₂) :
    (f₁.mul g₁).Homotopic (f₂.mul g₂) := by
  have h1f : f₁ 1 = f₂ 1 := hf.target_eq
  have h1g : g₁ 1 = g₂ 1 := hg.target_eq
  have hpf : (f₁.toPath.cast rfl h1f.symm).Homotopic f₂.toPath :=
    (f₁.homotopic_iff_path_homotopic h1f).mp hf
  have hpg : (g₁.toPath.cast rfl h1g.symm).Homotopic g₂.toPath :=
    (g₁.homotopic_iff_path_homotopic h1g).mp hg
  let mulR : C(SO3, SO3) := ⟨(· * f₂ 1), continuous_mul_const (f₂ 1)⟩
  have hpg_map :
      ((g₁.toPath.cast rfl h1g.symm).map mulR.continuous).Homotopic
        (g₂.toPath.map mulR.continuous) :=
    hpg.map mulR
  have hpg_cast :
      (((g₁.toPath.cast rfl h1g.symm).map mulR.continuous).cast
        (one_mul (f₂ 1)).symm rfl).Homotopic (g₂.shiftRightPath (f₂ 1)) :=
    path_homotopic_cast_eq hpg_map (one_mul (f₂ 1)).symm rfl
  refine homotopic_of_path_homotopic (h := hpf.hcomp hpg_cast) (fun t ↦ ?_) (fun t ↦ rfl)
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [mul_apply_le f₁ g₁ ht, Path.trans_apply]
    simp only [ht, ↓reduceDIte]
    rfl
  · rw [mul_apply_ge f₁ g₁ ht, Path.trans_apply]
    split_ifs with h
    · have h1 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ :
          unitInterval) = 1 := by
        ext; simp only [Set.Icc.coe_one]; linarith
      have h2 : (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ :
          unitInterval) = 0 := by
        ext; simp only [Set.Icc.coe_zero]; linarith
      rw [h1, h2]
      change g₁ 0 * f₁ 1 = f₁ 1
      simp
    · change g₁ _ * f₁ 1 = g₁ _ * f₂ 1
      rw [h1f]

/-- Shifted-reversal inversion respects homotopy of topological flips. -/
theorem Homotopic.inv {f₁ f₂ : TopologicalFlip} (hf : f₁.Homotopic f₂) :
    f₁.inv.Homotopic f₂.inv := by
  have h1f : f₁ 1 = f₂ 1 := hf.target_eq
  have hpf : (f₁.toPath.cast rfl h1f.symm).Homotopic f₂.toPath :=
    (f₁.homotopic_iff_path_homotopic h1f).mp hf
  let mulR : C(SO3, SO3) := ⟨(· * (f₂ 1)⁻¹), continuous_mul_const (f₂ 1)⁻¹⟩
  have hmap :
      ((f₁.toPath.cast rfl h1f.symm).symm.map mulR.continuous).Homotopic
        (f₂.toPath.symm.map mulR.continuous) :=
    hpf.symm₂.map mulR
  have hcast := path_homotopic_cast_eq hmap (mul_inv_cancel (f₂ 1)).symm (one_mul (f₂ 1)⁻¹).symm
  refine homotopic_of_path_homotopic (h := hcast) (fun t ↦ ?_) (fun t ↦ rfl)
  change f₁ (unitInterval.symm t) * (f₁ 1)⁻¹ = f₁ (unitInterval.symm t) * (f₂ 1)⁻¹
  rw [h1f]

/-- Associativity of shifted concatenation up to homotopy of topological flips. -/
theorem mul_assoc_homotopic (f g h : TopologicalFlip) :
    ((f.mul g).mul h).Homotopic (f.mul (g.mul h)) := by
  let p₁ : Path (1 : SO3) (f 1) := f.toPath
  let p₂ : Path (f 1) (g 1 * f 1) := g.shiftRightPath (f 1)
  let p₃ : Path (g 1 * f 1) (h 1 * (g 1 * f 1)) := h.shiftRightPath (g 1 * f 1)
  refine homotopic_of_path_homotopic (h := Path.Homotopic.trans_assoc p₁ p₂ p₃)
    (fun t ↦ ?_) (fun t ↦ ?_)
  · change ((f.mul g).toPath.trans (h.shiftRightPath ((f.mul g) 1))) t =
      ((p₁.trans p₂).trans p₃) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rfl
    · change h _ * (f.mul g) 1 = h _ * (g 1 * f 1)
      rw [mul_target]
  · change (f.toPath.trans ((g.mul h).shiftRightPath (f 1))) t = (p₁.trans (p₂.trans p₃)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rfl
    · change (g.toPath.trans (h.shiftRightPath (g 1))) _ * f 1 = (p₂.trans p₃) _
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht2
      · rfl
      · change (h _ * g 1) * f 1 = h _ * (g 1 * f 1)
        rw [mul_assoc]

/-- Left identity law: `ollie.mul f` is homotopic to `f`. -/
theorem one_mul_homotopic (f : TopologicalFlip) : (ollie.mul f).Homotopic f := by
  refine homotopic_of_path_homotopic (h := Path.Homotopic.refl_trans f.toPath)
    (fun t ↦ ?_) (fun t ↦ rfl)
  change (ollie.toPath.trans (f.shiftRightPath (ollie 1))) t = ((Path.refl 1).trans f.toPath) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with ht
  · rfl
  · change f _ * ollie 1 = f _
    simp

/-- Right identity law: `f.mul ollie` is homotopic to `f`. -/
theorem mul_one_homotopic (f : TopologicalFlip) : (f.mul ollie).Homotopic f := by
  refine homotopic_of_path_homotopic (h := Path.Homotopic.trans_refl f.toPath)
    (fun t ↦ ?_) (fun t ↦ rfl)
  change (f.toPath.trans (ollie.shiftRightPath (f 1))) t = (f.toPath.trans (Path.refl (f 1))) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with ht
  · rfl
  · change ollie _ * f 1 = f 1
    simp

/-- Left inverse law: `f.inv.mul f` is homotopic to `ollie`. -/
theorem inv_mul_homotopic (f : TopologicalFlip) : (f.inv.mul f).Homotopic ollie := by
  let p : Path (1 : SO3) (f 1)⁻¹ :=
    (f.toPath.symm.map (continuous_mul_const (f 1)⁻¹)).cast (mul_inv_cancel (f 1)).symm
      (one_mul (f 1)⁻¹).symm
  refine homotopic_of_path_homotopic (h := Path.Homotopic.trans_symm p)
    (fun t ↦ ?_) (fun t ↦ rfl)
  change (f.inv.toPath.trans (f.shiftRightPath (f.inv 1))) t = (p.trans p.symm) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with ht
  · rfl
  · change f _ * f.inv 1 = f (unitInterval.symm (unitInterval.symm _)) * (f 1)⁻¹
    rw [inv_target, unitInterval.symm_symm]

/-- Right inverse law: `f.mul f.inv` is homotopic to `ollie`. -/
theorem mul_inv_homotopic (f : TopologicalFlip) : (f.mul f.inv).Homotopic ollie := by
  refine homotopic_of_path_homotopic (h := Path.Homotopic.trans_symm f.toPath)
    (fun t ↦ ?_) (fun t ↦ rfl)
  change (f.toPath.trans (f.inv.shiftRightPath (f 1))) t = (f.toPath.trans f.toPath.symm) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with ht
  · rfl
  · change f.inv _ * f 1 = f (unitInterval.symm _)
    rw [inv_apply, mul_assoc, inv_mul_cancel, mul_one]

end TopologicalFlip

/-! ### Group Structure on `[TF]` -/

/-- Group structure on the set $[TF]$ of homotopy classes of topological flips induced by
shifted concatenation, with identity `[ollie]` and inverse `[f]⁻¹ = [f.inv]`. -/
instance instGroupTopologicalFlipClass : Group TopologicalFlipClass where
  one := ollie.mkClass
  mul := Quotient.lift₂ (fun f g : TopologicalFlip ↦ (f.mul g).mkClass)
    (fun _ _ _ _ hf hg ↦ TopologicalFlip.mkClass_eq_iff.mpr (hf.mul hg))
  inv := Quotient.map TopologicalFlip.inv (fun _ _ hf ↦ hf.inv)
  mul_assoc x y z := by
    induction x with
    | mkClass f =>
      induction y with
      | mkClass g =>
        induction z with
        | mkClass h =>
          exact TopologicalFlip.mkClass_eq_iff.mpr (TopologicalFlip.mul_assoc_homotopic f g h)
  one_mul x := by
    induction x with
    | mkClass f =>
      exact TopologicalFlip.mkClass_eq_iff.mpr (TopologicalFlip.one_mul_homotopic f)
  mul_one x := by
    induction x with
    | mkClass f =>
      exact TopologicalFlip.mkClass_eq_iff.mpr (TopologicalFlip.mul_one_homotopic f)
  inv_mul_cancel x := by
    induction x with
    | mkClass f =>
      exact TopologicalFlip.mkClass_eq_iff.mpr (TopologicalFlip.inv_mul_homotopic f)

/-- The homotopy class of the ollie is the identity element of `TopologicalFlipClass`. -/
@[simp]
theorem ollie_mkClass_eq_one : ollie.mkClass = 1 := rfl

/-- Multiplication of homotopy classes is represented by `TopologicalFlip.mul`. -/
@[simp]
theorem mkClass_mul (f g : TopologicalFlip) : f.mkClass * g.mkClass = (f.mul g).mkClass := rfl

/-- Inversion of homotopy classes is represented by `TopologicalFlip.inv`. -/
@[simp]
theorem mkClass_inv (f : TopologicalFlip) : f.mkClass⁻¹ = f.inv.mkClass := rfl

/-- When $f(1) = I_3$, the group product $[f] \ast [g]$ is represented by $f \# g$. -/
theorem mkClass_mul_of_target_eq_one {f g : TopologicalFlip} (hf : f 1 = 1) :
    f.mkClass * g.mkClass = (f.concatOfTargetEqOne g hf).mkClass := by
  rw [mkClass_mul]
  congr 1
  ext1 t
  exact TopologicalFlip.mul_apply_of_target_eq_one f g hf t

/-- When $f(1) = \mathcal{O}$, the group product $[f] \ast [g]$ is represented by
$f \# g_\mathcal{O}$. -/
theorem mkClass_mul_of_target_eq_flipO {f g : TopologicalFlip} (hf : f 1 = flipO) :
    f.mkClass * g.mkClass = (f.concatShiftOOfTargetEqFlipO g hf).mkClass := by
  rw [mkClass_mul]
  congr 1
  ext1 t
  exact TopologicalFlip.mul_apply_of_target_eq_flipO f g hf t

/-! ### Non-Normality of `⟨O⟩` in `SO(3)` -/

/-- The cyclic subgroup $\langle \mathcal{O} \rangle$ is not a normal subgroup of
$\mathrm{SO}(3)$: conjugating $\mathcal{O}$ by a $90^\circ$ rotation about the $x$-axis yields
$\mathrm{diag}(-1, 1, -1) \notin \{I_3, \mathcal{O}\}$. -/
theorem not_normal_zpowers_flipO : ¬ (Subgroup.zpowers flipO).Normal := by
  intro hnorm
  have hconj : rotX (π / 2) * flipO * (rotX (π / 2))⁻¹ ∈ Subgroup.zpowers flipO :=
    hnorm.conj_mem flipO (Subgroup.mem_zpowers flipO) (rotX (π / 2))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hconj
  have hpow : flipO ^ n = 1 ∨ flipO ^ n = flipO := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine Or.inl ?_
      rw [← two_mul, _root_.zpow_mul, flipO_zpow_two, _root_.one_zpow]
    · refine Or.inr ?_
      rw [_root_.zpow_add, _root_.zpow_mul, flipO_zpow_two, _root_.one_zpow, one_mul, zpow_one]
  have h22 : (rotX (π / 2) * flipO * (rotX (π / 2))⁻¹) 2 2 = -1 := by
    simp [Fin.sum_univ_three]
  rw [← hn] at h22
  rcases hpow with h1 | hO
  · rw [h1] at h22
    norm_num at h22
  · rw [hO] at h22
    norm_num at h22

/-! ### Powers of the Shove-it and Explicit Spreading Homotopy -/

/-- Pointwise equality $S \ast S = S^2$ on $[0, 1]$ between the shifted concatenation of two
180 shove-its and the 360 shove-it. -/
theorem shoveIt_mul_shoveIt_eq_shoveIt360 : shoveIt.mul shoveIt = shoveIt360 := by
  ext1 t
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [TopologicalFlip.mul_apply_le shoveIt shoveIt ht, shoveIt_apply, shoveIt360_apply]
    congr 1
    ring
  · rw [TopologicalFlip.mul_apply_ge shoveIt shoveIt ht, shoveIt_apply, shoveIt_one, ← rotZ_pi,
      ← rotZ_add, shoveIt360_apply]
    congr 1
    ring

/-- The square of the shove-it class equals the class of the 360 shove-it. -/
theorem mkClass_shoveIt_sq : shoveIt.mkClass ^ 2 = shoveIt360.mkClass := by
  rw [sq, mkClass_mul, shoveIt_mul_shoveIt_eq_shoveIt360]

private lemma spread_arg_pos (s : unitInterval) : (0 : ℝ) < (s : ℝ) + 1 := by
  linarith [s.2.1]

/-- Spreading homotopy $F : [0, 1] \times [0, 1] \to \mathrm{SO}(3)$ deforming the first-half
360 shove-it ($s = 0$) into the full-interval 360 shove-it ($s = 1$). -/
def spreadShoveIt360 : C(↥unitInterval × ↥unitInterval, SO3) :=
  ⟨fun p ↦ shoveIt360 (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) / ((p.1 : ℝ) + 1))),
    by
      refine shoveIt360.continuous.comp (continuous_projIcc.comp ?_)
      exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).div
        ((continuous_subtype_val.comp continuous_fst).add continuous_const)
        (fun p ↦ (spread_arg_pos p.1).ne')⟩

/-- Evaluation of `spreadShoveIt360` for $t \le (s + 1) / 2$. -/
theorem spreadShoveIt360_apply_le (s t : unitInterval) (h : (t : ℝ) ≤ ((s : ℝ) + 1) / 2) :
    spreadShoveIt360 (s, t) =
      shoveIt360 ⟨2 * (t : ℝ) / ((s : ℝ) + 1),
        div_nonneg (by linarith [t.2.1]) (by linarith [s.2.1]),
        (div_le_one (by linarith [s.2.1])).2 (by linarith)⟩ := by
  change shoveIt360 (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) / ((s : ℝ) + 1))) = _
  congr 1
  exact Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg (by linarith [t.2.1]) (spread_arg_pos s).le,
      (div_le_one (spread_arg_pos s)).2 (by linarith)⟩

/-- Evaluation of `spreadShoveIt360` for $t \ge (s + 1) / 2$, where it is constant at $I_3$. -/
theorem spreadShoveIt360_apply_ge (s t : unitInterval) (h : ((s : ℝ) + 1) / 2 ≤ (t : ℝ)) :
    spreadShoveIt360 (s, t) = 1 := by
  have h1 : (1 : ℝ) ≤ 2 * (t : ℝ) / ((s : ℝ) + 1) :=
    (one_le_div (spread_arg_pos s)).2 (by linarith)
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) / ((s : ℝ) + 1)) = 1 :=
    Set.projIcc_of_right_le zero_le_one h1
  change shoveIt360 (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) / ((s : ℝ) + 1))) = 1
  rw [hproj, shoveIt360_one]

/-- Piecewise formula for `spreadShoveIt360`. -/
theorem spreadShoveIt360_apply (s t : unitInterval) :
    spreadShoveIt360 (s, t) =
      if h : (t : ℝ) ≤ ((s : ℝ) + 1) / 2 then
        shoveIt360 ⟨2 * (t : ℝ) / ((s : ℝ) + 1),
          div_nonneg (by linarith [t.2.1]) (by linarith [s.2.1]),
          (div_le_one (by linarith [s.2.1])).2 (by linarith)⟩
      else 1 := by
  split_ifs with h
  · exact spreadShoveIt360_apply_le s t h
  · exact spreadShoveIt360_apply_ge s t (not_le.1 h).le

/-- Spreading homotopy $G : [0, 1] \times [0, 1] \to \mathrm{SO}(3)$ deforming the second-half
180 shove-it ($s = 0$) into the full-interval 180 shove-it ($s = 1$). -/
def spreadShoveIt : C(↥unitInterval × ↥unitInterval, SO3) :=
  ⟨fun p ↦ shoveIt (Set.projIcc (0 : ℝ) 1 zero_le_one
      ((2 * (p.2 : ℝ) + (p.1 : ℝ) - 1) / ((p.1 : ℝ) + 1))),
    by
      refine shoveIt.continuous.comp (continuous_projIcc.comp ?_)
      exact (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add
        (continuous_subtype_val.comp continuous_fst)).sub continuous_const).div
        ((continuous_subtype_val.comp continuous_fst).add continuous_const)
        (fun p ↦ (spread_arg_pos p.1).ne')⟩

/-- Evaluation of `spreadShoveIt` for $t \ge (1 - s) / 2$. -/
theorem spreadShoveIt_apply_ge (s t : unitInterval) (h : (1 - (s : ℝ)) / 2 ≤ (t : ℝ)) :
    spreadShoveIt (s, t) =
      shoveIt ⟨(2 * (t : ℝ) + (s : ℝ) - 1) / ((s : ℝ) + 1),
        div_nonneg (by linarith) (by linarith [s.2.1]),
        (div_le_one (by linarith [s.2.1])).2 (by linarith [t.2.2])⟩ := by
  change shoveIt (Set.projIcc (0 : ℝ) 1 zero_le_one
    ((2 * (t : ℝ) + (s : ℝ) - 1) / ((s : ℝ) + 1))) = _
  congr 1
  exact Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg (by linarith) (spread_arg_pos s).le,
      (div_le_one (spread_arg_pos s)).2 (by linarith [t.2.2])⟩

/-- Evaluation of `spreadShoveIt` for $t \le (1 - s) / 2$, where it is constant at $I_3$. -/
theorem spreadShoveIt_apply_le (s t : unitInterval) (h : (t : ℝ) ≤ (1 - (s : ℝ)) / 2) :
    spreadShoveIt (s, t) = 1 := by
  have h0 : (2 * (t : ℝ) + (s : ℝ) - 1) / ((s : ℝ) + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (spread_arg_pos s).le
  have hproj :
      Set.projIcc (0 : ℝ) 1 zero_le_one ((2 * (t : ℝ) + (s : ℝ) - 1) / ((s : ℝ) + 1)) = 0 :=
    Set.projIcc_of_le_left zero_le_one h0
  change shoveIt (Set.projIcc (0 : ℝ) 1 zero_le_one
    ((2 * (t : ℝ) + (s : ℝ) - 1) / ((s : ℝ) + 1))) = 1
  rw [hproj, shoveIt.at_zero]

/-- Piecewise formula for `spreadShoveIt`. -/
theorem spreadShoveIt_apply (s t : unitInterval) :
    spreadShoveIt (s, t) =
      if h : (1 - (s : ℝ)) / 2 ≤ (t : ℝ) then
        shoveIt ⟨(2 * (t : ℝ) + (s : ℝ) - 1) / ((s : ℝ) + 1),
          div_nonneg (by linarith) (by linarith [s.2.1]),
          (div_le_one (by linarith [s.2.1])).2 (by linarith [t.2.2])⟩
      else 1 := by
  split_ifs with h
  · exact spreadShoveIt_apply_ge s t h
  · exact spreadShoveIt_apply_le s t (not_le.1 h).le

/-- Explicit homotopy $H(s, t) = F(s, t) G(s, t)$ deforming the concatenation `shoveIt360.mul
shoveIt` into the 540 shove-it `shoveItPow 3`. -/
def homotopyShoveIt360MulShoveItTo540 :
    TopologicalFlip.Homotopy (shoveIt360.mul shoveIt) (shoveItPow 3) where
  toContinuousMap :=
    ⟨fun p ↦ spreadShoveIt360 p * spreadShoveIt p,
      spreadShoveIt360.continuous.mul spreadShoveIt.continuous⟩
  map_zero_left' t := by
    change spreadShoveIt360 (0, t) * spreadShoveIt (0, t) = (shoveIt360.mul shoveIt) t
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · rw [spreadShoveIt360_apply_le 0 t (by simpa using ht),
        spreadShoveIt_apply_le 0 t (by simpa using ht), mul_one,
        TopologicalFlip.mul_apply_le shoveIt360 shoveIt ht]
      congr 1; ext; simp
    · rw [spreadShoveIt360_apply_ge 0 t (by simpa using ht),
        spreadShoveIt_apply_ge 0 t (by simpa using ht), one_mul,
        TopologicalFlip.mul_apply_ge shoveIt360 shoveIt ht, shoveIt360_one, mul_one]
      congr 1; ext; simp
  map_one_left' t := by
    change spreadShoveIt360 (1, t) * spreadShoveIt (1, t) = shoveItPow 3 t
    rw [spreadShoveIt360_apply_le 1 t (by simp only [Set.Icc.coe_one]; linarith [t.2.2]),
      spreadShoveIt_apply_ge 1 t (by simp [t.2.1])]
    simp only [shoveIt360_apply, shoveIt_apply, shoveItPow_apply, Set.Icc.coe_one, ← rotZ_add]
    congr 1
    ring
  at_zero' s := by
    change spreadShoveIt360 (s, 0) * spreadShoveIt (s, 0) = 1
    rw [spreadShoveIt360_apply_le s 0 (by simp; linarith [s.2.1]),
      spreadShoveIt_apply_le s 0 (by simp; linarith [s.2.2])]
    simp
  at_one' s := by
    change spreadShoveIt360 (s, 1) * spreadShoveIt (s, 1) = 1 ∨
      spreadShoveIt360 (s, 1) * spreadShoveIt (s, 1) = flipO
    refine Or.inr ?_
    rw [spreadShoveIt360_apply_ge s 1 (by simp; linarith [s.2.2]),
      spreadShoveIt_apply_ge s 1 (by simp; linarith [s.2.1]), one_mul]
    have h1 : (⟨(2 * ((1 : unitInterval) : ℝ) + (s : ℝ) - 1) / ((s : ℝ) + 1),
        div_nonneg (by simp; linarith [s.2.1]) (spread_arg_pos s).le,
        (div_le_one (spread_arg_pos s)).2 (by simp; linarith)⟩ : unitInterval) = 1 := by
      ext
      simp only [Set.Icc.coe_one]
      have hpos : (s : ℝ) + 1 ≠ 0 := (spread_arg_pos s).ne'
      field_simp [hpos]
      ring
    rw [h1, shoveIt_one]

/-- Pointwise evaluation of `homotopyShoveIt360MulShoveItTo540`. -/
@[simp]
theorem homotopyShoveIt360MulShoveItTo540_apply (s t : unitInterval) :
    homotopyShoveIt360MulShoveItTo540 (s, t) = spreadShoveIt360 (s, t) * spreadShoveIt (s, t) :=
  rfl

/-- The cube of the shove-it class equals the class of the 540 shove-it. -/
theorem mkClass_shoveIt_cube : shoveIt.mkClass ^ 3 = (shoveItPow 3).mkClass := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, mkClass_shoveIt_sq, mkClass_mul]
  exact TopologicalFlip.mkClass_eq_iff.mpr ⟨homotopyShoveIt360MulShoveItTo540⟩

private lemma shoveItPow_zero_eq_ollie : shoveItPow 0 = ollie := by
  ext1 t; simp

private lemma shoveItPow_one_eq_shoveIt : shoveItPow 1 = shoveIt := by
  ext1 t; simp

private lemma shoveItPow_two_eq_shoveIt360 : shoveItPow 2 = shoveIt360 := by
  ext1 t
  simp only [shoveItPow_apply, shoveIt360_apply, Int.cast_ofNat]

/-- For each $n \in \{0, 1, 2, 3\}$, the $n$-th group power $[S]^n$ in $[TF]$ equals the class
$[S^n]$ of the $n$-fold shove-it. -/
theorem mkClass_shoveIt_pow_fin4 (n : Fin 4) :
    shoveIt.mkClass ^ (n : ℕ) = (shoveItPow n).mkClass := by
  fin_cases n
  · simp [shoveItPow_zero_eq_ollie]
  · simp [shoveItPow_one_eq_shoveIt]
  · simpa [shoveItPow_two_eq_shoveIt360] using mkClass_shoveIt_sq
  · exact mkClass_shoveIt_cube

/-- The shove-it class `[shoveIt]` has order `4` in the group `TopologicalFlipClass`. -/
theorem orderOf_mkClass_shoveIt : orderOf shoveIt.mkClass = 4 := by
  have hdvd : orderOf shoveIt.mkClass ∣ 4 := by
    rw [← card_topologicalFlipClass]
    exact orderOf_dvd_card
  have hpos : 0 < orderOf shoveIt.mkClass := orderOf_pos shoveIt.mkClass
  have hle : orderOf shoveIt.mkClass ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne : ∀ n : Fin 4, (n : ℕ) ≠ 0 → shoveIt.mkClass ^ (n : ℕ) ≠ 1 := by
    intro n hn h
    rw [mkClass_shoveIt_pow_fin4 n, ← ollie_mkClass_eq_one, ← shoveItPow_zero_eq_ollie,
      TopologicalFlip.mkClass_eq_iff] at h
    have h0 : n = 0 := (shoveItPow_homotopic_iff n 0).mp h
    exact hn (congrArg Fin.val h0)
  have hpow := pow_orderOf_eq_one shoveIt.mkClass
  interval_cases hord : orderOf shoveIt.mkClass
  · exact absurd hpow (hne 1 (by decide))
  · exact absurd hpow (hne 2 (by decide))
  · exact absurd hpow (hne 3 (by decide))
  · rfl

/-- For every integer $n \in \mathbb{Z}$, the group power $[S]^n$ in $[TF]$ equals the class
$[S^n]$ of the $n$-fold shove-it. -/
theorem mkClass_shoveIt_zpow (n : ℤ) : shoveIt.mkClass ^ n = (shoveItPow n).mkClass := by
  have h4 : shoveIt.mkClass ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← orderOf_mkClass_shoveIt,
      pow_orderOf_eq_one]
  have hdiv : shoveIt.mkClass ^ n = shoveIt.mkClass ^ (n % 4) := by
    conv_lhs =>
      rw [← Int.mul_ediv_add_emod n 4, _root_.zpow_add, _root_.zpow_mul, h4,
        _root_.one_zpow, one_mul]
  have hnonneg : 0 ≤ n % 4 := Int.emod_nonneg n (by decide)
  have hlt : n % 4 < 4 := Int.emod_lt_of_pos n (by decide)
  lift n % 4 to ℕ using hnonneg with m hm
  have hm_lt : m < 4 := by omega
  let mf : Fin 4 := ⟨m, hm_lt⟩
  rw [hdiv, zpow_natCast, mkClass_shoveIt_pow_fin4 mf, TopologicalFlip.mkClass_eq_iff,
    topologicalFlip_homotopic_iff_lift_target_eq, ← sigmaPow_eq_shoveItPow_lift,
    ← sigmaPow_eq_shoveItPow_lift, sigmaPow_one, sigmaPow_one]
  have hk4 : (-kUnit) ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, neg_kUnit_pow_four]
  conv_rhs =>
    rw [← Int.mul_ediv_add_emod n 4, _root_.zpow_add, _root_.zpow_mul, hk4,
      _root_.one_zpow, one_mul, ← hm]

/-! ### The Group Isomorphism `Λ = ev₁ ∘ λ` -/

private lemma lambda_shoveItPow (n : ℤ) :
    ((ev1Equiv (liftingEquiv (shoveItPow n).mkClass) : Subgroup.zpowers kUnit) : Sphere3) =
      (-kUnit) ^ n := by
  rw [liftingEquiv_mkClass, coe_ev1Equiv_mkClass, ← sigmaPow_eq_shoveItPow_lift, sigmaPow_one]

/-- The group isomorphism $\Lambda = \mathrm{ev}_1 \circ \lambda : [TF] \xrightarrow{\sim}
\langle \mathbf{k} \rangle$ sending a homotopy class of topological flips to the endpoint of its
unique quaternionic lift. -/
def Lambda : TopologicalFlipClass ≃* Subgroup.zpowers kUnit where
  toEquiv := liftingEquiv.trans ev1Equiv
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := fin4EquivTopologicalFlipClass.surjective x
    obtain ⟨b, rfl⟩ := fin4EquivTopologicalFlipClass.surjective y
    simp only [fin4EquivTopologicalFlipClass_apply, Equiv.toFun_as_coe, Equiv.trans_apply]
    rw [← mkClass_shoveIt_pow_fin4 a, ← mkClass_shoveIt_pow_fin4 b, ← pow_add,
      ← zpow_natCast shoveIt.mkClass (a.val + b.val), mkClass_shoveIt_zpow,
      mkClass_shoveIt_pow_fin4 a, mkClass_shoveIt_pow_fin4 b]
    apply Subtype.ext
    rw [Subgroup.coe_mul, lambda_shoveItPow, lambda_shoveItPow, lambda_shoveItPow,
      Nat.cast_add, _root_.zpow_add]

/-- Underlying evaluation formula $\Lambda(x) = \mathrm{ev}_1(\lambda(x))$. -/
theorem Lambda_apply (x : TopologicalFlipClass) : Lambda x = ev1Equiv (liftingEquiv x) := rfl

/-- Evaluation of $\Lambda$ on a homotopy class `[R]` gives the endpoint `R.lift 1` in
`Subgroup.zpowers kUnit`. -/
@[simp]
theorem Lambda_mkClass (R : TopologicalFlip) :
    Lambda R.mkClass = ⟨R.lift 1, R.lift.at_one⟩ := rfl

/-! ### Cyclic Group Isomorphism, Four Tricks Theorem, and Representative Tables -/

/-- Explicit group isomorphism
$\langle \mathbf{k} \rangle \xrightarrow{\sim} \mathbb{Z}/4\mathbb{Z}$ (written multiplicatively)
sending $-\mathbf{k} \mapsto 1$, matching the shove-it generator convention
($1 \mapsto 0$, $-\mathbf{k} \mapsto 1$, $-1 \mapsto 2$, $\mathbf{k} \mapsto 3$). -/
def zpowersKUnitMulEquivZMod4 : Subgroup.zpowers kUnit ≃* Multiplicative (ZMod 4) :=
  zpowersKUnitMulEquiv.trans (MulEquiv.inv (Multiplicative (ZMod 4)))

/-- Under `zpowersKUnitMulEquivZMod4`, `1` maps to residue class `0`. -/
theorem zpowersKUnitMulEquivZMod4_one (h : (1 : Sphere3) ∈ Subgroup.zpowers kUnit) :
    zpowersKUnitMulEquivZMod4 ⟨1, h⟩ = Multiplicative.ofAdd 0 := by
  change (zpowersKUnitMulEquiv 1)⁻¹ = Multiplicative.ofAdd 0
  rw [zpowersKUnitMulEquiv_one, inv_one]
  rfl

/-- Under `zpowersKUnitMulEquivZMod4`, `-kUnit` maps to residue class `1`. -/
theorem zpowersKUnitMulEquivZMod4_neg_kUnit (h : -kUnit ∈ Subgroup.zpowers kUnit) :
    zpowersKUnitMulEquivZMod4 ⟨-kUnit, h⟩ = Multiplicative.ofAdd 1 := by
  change (zpowersKUnitMulEquiv ⟨-kUnit, h⟩)⁻¹ = Multiplicative.ofAdd 1
  rw [zpowersKUnitMulEquiv_neg_kUnit, ← ofAdd_neg]
  decide

/-- Under `zpowersKUnitMulEquivZMod4`, `-1` maps to residue class `2`. -/
theorem zpowersKUnitMulEquivZMod4_neg_one (h : (-1 : Sphere3) ∈ Subgroup.zpowers kUnit) :
    zpowersKUnitMulEquivZMod4 ⟨-1, h⟩ = Multiplicative.ofAdd 2 := by
  change (zpowersKUnitMulEquiv ⟨-1, h⟩)⁻¹ = Multiplicative.ofAdd 2
  rw [zpowersKUnitMulEquiv_neg_one, ← ofAdd_neg]
  decide

/-- Under `zpowersKUnitMulEquivZMod4`, `kUnit` maps to residue class `3`. -/
theorem zpowersKUnitMulEquivZMod4_kUnit (h : kUnit ∈ Subgroup.zpowers kUnit) :
    zpowersKUnitMulEquivZMod4 ⟨kUnit, h⟩ = Multiplicative.ofAdd 3 := by
  change (zpowersKUnitMulEquiv ⟨kUnit, h⟩)⁻¹ = Multiplicative.ofAdd 3
  rw [zpowersKUnitMulEquiv_kUnit, ← ofAdd_neg]
  decide

/-- Explicit group isomorphism $[TF] \xrightarrow{\sim} \mathbb{Z}/4\mathbb{Z}$ sending the
shove-it class `[shoveIt]` to the generator `1`. -/
def topologicalFlipClassMulEquivZMod4 : TopologicalFlipClass ≃* Multiplicative (ZMod 4) :=
  Lambda.trans zpowersKUnitMulEquivZMod4

/-- **Four Tricks Theorem (Full Statement)**: there are exactly four homotopy classes of
topological flips, and the set of homotopy classes carries a group structure isomorphic to the
cyclic group $\mathbb{Z}/4\mathbb{Z}$. -/
theorem four_tricks_theorem :
    Fintype.card TopologicalFlipClass = 4 ∧
      Nonempty (TopologicalFlipClass ≃* Multiplicative (ZMod 4)) :=
  ⟨card_topologicalFlipClass, ⟨topologicalFlipClassMulEquivZMod4⟩⟩

private lemma zmod4_of_lift_one {R : TopologicalFlip} {q : Sphere3}
    (hq : q ∈ Subgroup.zpowers kUnit) (h : R.lift 1 = q) :
    topologicalFlipClassMulEquivZMod4 R.mkClass = zpowersKUnitMulEquivZMod4 ⟨q, hq⟩ := by
  change zpowersKUnitMulEquivZMod4 (Lambda R.mkClass) = zpowersKUnitMulEquivZMod4 ⟨q, hq⟩
  congr 1; exact Subtype.ext h

private lemma zmod4_eq_zero_of_lift {R : TopologicalFlip} (h : R.lift 1 = 1) :
    topologicalFlipClassMulEquivZMod4 R.mkClass = Multiplicative.ofAdd 0 := by
  rw [zmod4_of_lift_one (Subgroup.one_mem _) h, zpowersKUnitMulEquivZMod4_one]

private lemma zmod4_eq_one_of_lift {R : TopologicalFlip} (h : R.lift 1 = -kUnit) :
    topologicalFlipClassMulEquivZMod4 R.mkClass = Multiplicative.ofAdd 1 := by
  rw [zmod4_of_lift_one ((mem_zpowers_kUnit_iff (-kUnit)).mpr (Or.inr (Or.inr (Or.inr rfl)))) h,
    zpowersKUnitMulEquivZMod4_neg_kUnit]

private lemma zmod4_eq_two_of_lift {R : TopologicalFlip} (h : R.lift 1 = -1) :
    topologicalFlipClassMulEquivZMod4 R.mkClass = Multiplicative.ofAdd 2 := by
  rw [zmod4_of_lift_one ((mem_zpowers_kUnit_iff (-1)).mpr (Or.inr (Or.inr (Or.inl rfl)))) h,
    zpowersKUnitMulEquivZMod4_neg_one]

private lemma zmod4_eq_three_of_lift {R : TopologicalFlip} (h : R.lift 1 = kUnit) :
    topologicalFlipClassMulEquivZMod4 R.mkClass = Multiplicative.ofAdd 3 := by
  rw [zmod4_of_lift_one (Subgroup.mem_zpowers kUnit) h, zpowersKUnitMulEquivZMod4_kUnit]

private lemma lift_one_of_pointwise_mul {R F G : TopologicalFlip}
    (h : ∀ t, G t = R t * F t) : G.lift 1 = R.lift 1 * F.lift 1 := by
  let liftCurve : QuaternionicFlip :=
    { toContinuousMap := ⟨fun t ↦ R.lift t * F.lift t, by fun_prop⟩
      source' := by change R.lift 0 * F.lift 0 = 1; rw [R.lift.at_zero, F.lift.at_zero, mul_one]
      target' := Subgroup.mul_mem _ R.lift.at_one F.lift.at_one }
  have hlift : liftCurve = G.lift :=
    (TopologicalFlip.eq_lift_iff G liftCurve).mpr fun t ↦ by
      change rho (R.lift t * F.lift t) = G t
      rw [map_mul, R.rho_lift, F.rho_lift, h]
  rw [← hlift]; rfl

private lemma frontsideShoveIt_eq_shoveItPow_neg_one : frontsideShoveIt = shoveItPow (-1) := by
  ext1 t; simp only [frontsideShoveIt_apply, shoveItPow_apply, Int.cast_neg, Int.cast_one]
  congr 1; ring

private lemma neg_kUnit_zpow_neg_one : (-kUnit) ^ (-1 : ℤ) = kUnit := by
  rw [_root_.zpow_neg_one]
  exact inv_eq_of_mul_eq_one_left (by rw [mul_neg, ← sq, kUnit_sq, neg_neg])

/-- The ollie corresponds to residue class `0` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_ollie :
    topologicalFlipClassMulEquivZMod4 ollie.mkClass = Multiplicative.ofAdd 0 := by
  rw [ollie_mkClass_eq_one, map_one]; rfl

/-- The 180 shove-it corresponds to residue class `1` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_shoveIt :
    topologicalFlipClassMulEquivZMod4 shoveIt.mkClass = Multiplicative.ofAdd 1 :=
  zmod4_eq_one_of_lift (by rw [← sigma_eq_shoveIt_lift, sigma_one])

/-- The 360 shove-it corresponds to residue class `2` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_shoveIt360 :
    topologicalFlipClassMulEquivZMod4 shoveIt360.mkClass = Multiplicative.ofAdd 2 :=
  zmod4_eq_two_of_lift (by rw [← sigma360_eq_shoveIt360_lift, sigma360_one])

/-- The 540 shove-it corresponds to residue class `3` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_shoveIt540 :
    topologicalFlipClassMulEquivZMod4 (shoveItPow 3).mkClass = Multiplicative.ofAdd 3 :=
  zmod4_eq_three_of_lift (by rw [← sigmaPow_eq_shoveItPow_lift, sigma540_one])

/-- The kickflip corresponds to residue class `2` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_kickflip :
    topologicalFlipClassMulEquivZMod4 kickflip.mkClass = Multiplicative.ofAdd 2 :=
  zmod4_eq_two_of_lift (by rw [← kappa_eq_kickflip_lift, kappa_one])

/-- The varial kickflip corresponds to residue class `3` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_varialKickflip :
    topologicalFlipClassMulEquivZMod4 varialKickflip.mkClass = Multiplicative.ofAdd 3 :=
  zmod4_eq_three_of_lift (by rw [← quaternionicVarialKickflip_eq_lift,
    quaternionicVarialKickflip_one])

/-- The frontside 180 shove-it corresponds to residue class `3` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_frontsideShoveIt :
    topologicalFlipClassMulEquivZMod4 frontsideShoveIt.mkClass = Multiplicative.ofAdd 3 :=
  zmod4_eq_three_of_lift (by
    rw [frontsideShoveIt_eq_shoveItPow_neg_one, ← sigmaPow_eq_shoveItPow_lift, sigmaPow_one,
      neg_kUnit_zpow_neg_one])

/-- The double kickflip corresponds to residue class `0` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_doubleKickflip :
    topologicalFlipClassMulEquivZMod4 doubleKickflip.mkClass = Multiplicative.ofAdd 0 :=
  zmod4_eq_zero_of_lift (by rw [← doubleKappa_eq_doubleKickflip_lift, doubleKappa_one])

/-- The heelflip corresponds to residue class `2` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_heelflip :
    topologicalFlipClassMulEquivZMod4 heelflip.mkClass = Multiplicative.ofAdd 2 :=
  zmod4_eq_two_of_lift (by rw [← kappaInv_eq_heelflip_lift, kappaInv_one])

/-- The 360 flip corresponds to residue class `0` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_flip360 :
    topologicalFlipClassMulEquivZMod4 flip360.mkClass = Multiplicative.ofAdd 0 :=
  zmod4_eq_zero_of_lift (by
    rw [lift_one_of_pointwise_mul flip360_apply_eq_shoveIt360_mul, ← sigma360_eq_shoveIt360_lift,
      ← kappa_eq_kickflip_lift, sigma360_one, kappa_one, neg_mul_neg, one_mul])

/-- The varial heelflip corresponds to residue class `1` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_varialHeelflip :
    topologicalFlipClassMulEquivZMod4 varialHeelflip.mkClass = Multiplicative.ofAdd 1 :=
  zmod4_eq_one_of_lift (by
    rw [lift_one_of_pointwise_mul varialHeelflip_apply_eq_frontsideShoveIt_mul,
      frontsideShoveIt_eq_shoveItPow_neg_one, ← sigmaPow_eq_shoveItPow_lift,
      ← kappaInv_eq_heelflip_lift, sigmaPow_one, neg_kUnit_zpow_neg_one, kappaInv_one,
      mul_neg_one])

/-- The hardflip corresponds to residue class `1` in `ℤ/4ℤ`. -/
theorem topologicalFlipClassMulEquivZMod4_hardflip :
    topologicalFlipClassMulEquivZMod4 hardflip.mkClass = Multiplicative.ofAdd 1 :=
  zmod4_eq_one_of_lift (by rw [← quaternionicHardflip_eq_lift, quaternionicHardflip_one])

/-! ### Kickflip Order Relations -/

/-- The kickflip class has order dividing `2` in `TopologicalFlipClass`: $[K]^2 = 1$. -/
theorem mkClass_kickflip_sq : kickflip.mkClass ^ 2 = 1 := by
  apply topologicalFlipClassMulEquivZMod4.injective
  rw [map_pow, map_one, topologicalFlipClassMulEquivZMod4_kickflip, sq, ← ofAdd_add]
  decide

/-- The kickflip class is self-inverse in `TopologicalFlipClass`: $[K] = [K]^{-1}$. -/
theorem mkClass_kickflip_eq_inv : kickflip.mkClass = kickflip.mkClass⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← sq, mkClass_kickflip_sq])

end

end Papers.arxiv_2108_06307
