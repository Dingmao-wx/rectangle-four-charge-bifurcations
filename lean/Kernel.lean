import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
namespace Rectangle

/-- Component from one source, with squared transverse distance q. -/
def K (t q : ℝ) : ℝ := t / ((t^2 + q) * Real.sqrt (t^2 + q))

def F (t c : ℝ) := K t (c^2)

def D (t c : ℝ) := (c^2 - 2*t^2) / ((t^2+c^2)^2 * Real.sqrt (t^2+c^2))

lemma deriv_F {t : ℝ} (ht : 0 < t) (c : ℝ) :
    HasDerivAt (fun x => F x c) (D t c) t := by
  have hp : 0 < t^2 + c^2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have h : HasDerivAt (fun x => x^2 + c^2) (2*t) t := by
    simpa using (((hasDerivAt_id' t).pow 2).add_const (c^2))
  have hd := (hasDerivAt_id' t).div (h.mul (h.sqrt hp.ne')) (mul_pos hp hs).ne'
  unfold F K D
  convert hd using 1
  dsimp
  field_simp
  linear_combination -2*t^2*(t^2+c^2)^2*Real.sqrt (t^2+c^2) * Real.sq_sqrt hp.le

lemma near_bound {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (h : c ≤ t) :
    D t c ≤ -1 / (8*t^3) := by
  have hp : 0 < t^2 + c^2 := by positivity
  have hq : c^2 ≤ t^2 := by nlinarith
  have hs : Real.sqrt (t^2+c^2) ≤ 2*t :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hb : (t^2+c^2)^2 * Real.sqrt (t^2+c^2) ≤ (2*t^2)^2 * (2*t) := by
    gcongr
    nlinarith
  unfold D
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (-t^2)*(8*t^3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = -1 * ((2*t^2)^2 * (2*t)) := by ring
    _ ≤ _ := by linarith

lemma far_bound {t : ℝ} (ht : 0 < t) (c : ℝ) :
    D t c ≤ 1 / (12*t^3) := by
  have hp : 0 < t^2 + c^2 := by positivity
  have hs : t ≤ Real.sqrt (t^2+c^2) := by
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (t^2+c^2)]
  unfold D
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (12*t^2*(c^2-2*t^2))*t := by ring
    _ ≤ (t^2+c^2)^2*t :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (c^2-5*t^2)]) ht.le
    _ ≤ _ := by rw [one_mul]; gcongr

/-- A column with at least one transverse offset no larger than u. -/
theorem column {u w v : ℝ} (hu : 0 < u) (hw : u < w) (hv : 0 ≤ v)
    (h : v ≤ u) (b : ℝ) : F w v + F w b < F u v + F u b := by
  let f := fun t => F t v + F t b
  have diff : ∀ t ∈ Set.Icc u w, HasDerivAt f (D t v + D t b) t :=
    fun _ ht => (deriv_F (hu.trans_le ht.1) v).add (deriv_F (hu.trans_le ht.1) b)
  have anti : StrictAntiOn f (Set.Icc u w) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc u w)
      (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
    intro t ht
    have hm := interior_subset ht
    have ht' := hu.trans_le hm.1
    rw [(diff t hm).deriv]
    refine lt_of_le_of_lt (add_le_add (near_bound ht' hv (h.trans hm.1)) (far_bound ht' b)) ?_
    field_simp
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith [show 0 < t^3 by positivity]
  exact anti (Set.left_mem_Icc.mpr hw.le) (Set.right_mem_Icc.mpr hw.le) hw

end Rectangle
