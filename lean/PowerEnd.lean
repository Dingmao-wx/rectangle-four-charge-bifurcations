import PowerSharp
import PowerHess
import Rectangle

noncomputable section
open Filter Set Topology
namespace Riesz

variable {p a t : ℝ}

lemma dy_axis (ha : 0 < a) (p t : ℝ) :
    HasDerivAt (fun y => V p a 1 0 y 0) (2*p*diff p 1 a t) t := by
  have h : Regular a 1 0 t 0 := regular_box (by simpa using ha)
  have hd := (line_near p 0 1 0 h).self_of_nhds
  have eq := hd.unique (show HasDerivAt (line p a 1 0 t 0 0 1 0) (-p*E p 1 a t 0) 0
    from (dy p h) ▸ hd.differentiableAt.hasDerivAt)
  rw [eq] at hd
  have hl : HasDerivAt (fun u : ℝ => u-t) 1 t := (hasDerivAt_id' t).sub_const t
  have hd' : HasDerivAt (line p a 1 0 t 0 0 1 0) (-p*E p 1 a t 0) (t-t) := by
    rw [sub_self]
    exact hd
  convert hd'.comp (h := fun u : ℝ => u-t) t hl using 1
  · funext u
    simp [Function.comp,line,add_comm t (u-t)]
  · rw [column_form]
    unfold diff
    ring

/-- Strict descent on the null direction at the collision. -/
theorem critical_descent (hp : 0 < p) (ht : 0 < |t|) (ht' : |t| < 1) :
    V p (threshold p) 1 0 t 0 < V p (threshold p) 1 0 0 0 := by
  have hb := threshold_pos hp
  have he : V p (threshold p) 1 0 |t| 0 = V p (threshold p) 1 0 t 0 := by
    rcases abs_choice t with h|h
    · rw [h]
    · rw [h]
      unfold V Q
      rw [show -t-1 = -(t+1) by ring,show -t+1 = -(t-1) by ring,neg_sq,neg_sq]
      ring
  rw [← he]
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope (fun u => V p (threshold p) 1 0 u 0)
    (fun u => 2*p*diff p 1 (threshold p) u) ht
    (fun u _ => (dy_axis hb p u).continuousAt.continuousWithinAt) (fun u _ => dy_axis hb p u)
  have hn := mul_neg_of_pos_of_neg (show 0 < 2*p by positivity)
    (at_threshold hp hc.1 (hc.2.trans ht'))
  rw [eq,sub_zero,div_lt_iff₀ ht,zero_mul,sub_neg] at hn
  exact hn

lemma old_F (t c : ℝ) : F 1 t c = Rectangle.F t c := by
  by_cases h : t = 0
  · simp [h,F,Rectangle.F,Rectangle.K]
  have hq : 0 < t^2+c^2 := by positivity
  unfold F W Rectangle.F Rectangle.K
  rw [Real.rpow_sub_one hq.ne',neg_div,Real.rpow_neg hq.le,Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv,mul_inv_rev]

lemma old_E (A B x y : ℝ) : E 1 A B x y = Rectangle.E A B x y := by
  simp only [E,old_F,Rectangle.E]

theorem coulomb_regression (a : ℝ) : zeros 1 a = Rectangle.zeros a := by
  ext ⟨x,y,z⟩
  change ZeroField 1 a 1 x y z ↔ Rectangle.ZeroField a 1 x y z
  rw [planar one_pos, Rectangle.planar, old_E,old_E]
  rfl

end Riesz
