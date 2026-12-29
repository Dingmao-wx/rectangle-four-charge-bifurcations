import PowerBase

noncomputable section
open Filter Set Topology
namespace Riesz

variable {p u w v b : ℝ}

def g (t c : ℝ) := t/(t^2+c^2)
def pairDen (u w c : ℝ) := (u^2+c^2)*(w^2+c^2)

lemma rat_id (hu : 0 < u) (hw : 0 < w) (c : ℝ) :
    g u c - g w c = (w-u)*(u*w-c^2)/pairDen u w c := by
  unfold g pairDen
  field_simp
  ring

lemma compare_base (hu : 0 < u) (hw : u < w) (hv : 0 < v) (hb : v < b)
    (h : v*b ≤ u*w) : 0 ≤ g u v - g w v ∧ 0 ≤ g u v - g w v + (g u b - g w b) := by
  have hw' := hu.trans hw
  have hb' := hv.trans hb
  have hm : v^2 ≤ u*w := by nlinarith
  have h1 : 0 ≤ (w-u)*(u*w-v^2) := mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr hm)
  have pv : 0 < pairDen u w v := by unfold pairDen; positivity
  have pb : 0 < pairDen u w b := by unfold pairDen; positivity
  rw [rat_id hu hw',rat_id hu hw']
  refine ⟨div_nonneg h1 pv.le,?_⟩
  by_cases hh : b^2 ≤ u*w
  · exact add_nonneg (div_nonneg h1 pv.le)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr hh)) pb.le)
  have h2 : (w-u)*(u*w-b^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw.le) (sub_nonpos.mpr (le_of_not_ge hh))
  have hvD : pairDen u w v ≤ u*w*(u+w)^2 := calc
    _ ≤ (u^2+u*w)*(w^2+u*w) := by unfold pairDen; gcongr
    _ = _ := by ring
  have hbD : b^2*(u+w)^2 ≤ pairDen u w b := by
    unfold pairDen
    nlinarith [sq_nonneg (u*w-b^2)]
  have left := div_le_div_of_nonneg_left h1 pv hvD
  have right : (w-u)*(u*w-b^2)/(b^2*(u+w)^2) ≤ (w-u)*(u*w-b^2)/pairDen u w b :=
    (div_le_div_iff₀ (by positivity) pb).mpr (mul_le_mul_of_nonpos_left hbD h2)
  refine le_trans ?_ (add_le_add left right)
  rw [← neg_le_iff_add_nonneg, ← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hh' := mul_nonneg (mul_nonneg (sub_nonneg.mpr hw.le) (sq_nonneg (u+w)))
    (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) h 2))
  linarith

lemma improve (hp : 0 < p) (hu : 0 < u) (hw : u < w) (c : ℝ) :
    R p (w^2+c^2) * (g u c - g w c) < F p u c - F p w c := by
  have e : ∀ t : ℝ, 0 < t → F p t c = R p (t^2+c^2)*g t c := by
    intro t ht
    unfold F W R g
    rw [Real.rpow_sub_one (by positivity)]
    ring
  rw [e u hu,e w (hu.trans hw),mul_sub,sub_lt_sub_iff_right]
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg (by positivity)
    (by nlinarith) (by linarith)) (by unfold g; positivity)

theorem column (hp : 0 < p) (hu : 0 < u) (hw : u < w) (hv : 0 < v) (hb : v < b)
    (h : v*b ≤ u*w) : F p w v + F p w b < F p u v + F p u b := by
  obtain ⟨h1,h2⟩ := compare_base hu hw hv hb h
  have h3 : R p (w^2+b^2) ≤ R p (w^2+v^2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 h1
  have h5 := mul_nonneg (show 0 ≤ R p (w^2+b^2) by unfold R; positivity) h2
  linarith [improve hp hu hw v, improve hp hu hw b]

end Riesz
