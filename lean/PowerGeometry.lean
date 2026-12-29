import PowerPotential
import PowerCompare
import PowerAxis

noncomputable section
namespace Riesz

variable {p : ℝ}

lemma neg_F (t c : ℝ) : F p (-t) c = -F p t c := by simp [F,neg_mul]
lemma F_neg (t c : ℝ) : F p t (-c) = F p t c := by simp [F]

lemma neg_x (A B x y : ℝ) : E p A B (-x) y = -E p A B x y := by
  unfold E
  rw [show -x-A = -(x+A) by ring, show -x+A = -(x-A) by ring]
  simp only [neg_F]
  ring

lemma neg_y (A B x y : ℝ) : E p A B x (-y) = E p A B x y := by
  unfold E
  rw [show -y-B = -(y+B) by ring, show -y+B = -(y-B) by ring]
  simp only [F_neg]
  ring

lemma abs_E (A B x y : ℝ) : E p A B |x| |y| = 0 ↔ E p A B x y = 0 := by
  rcases abs_choice x with hx|hx <;> rcases abs_choice y with hy|hy <;>
    simp only [hx, hy, neg_x, neg_y, neg_eq_zero]

lemma center_line (A B y : ℝ) : E p A B 0 y = 0 := by
  have h := neg_x (p := p) A B 0 y
  rw [neg_zero] at h
  linarith

lemma inside {A B x y : ℝ} (ha : 0 < A) (he : E p A B x y = 0) : |x| < A := by
  by_contra! h
  have hl := sub_nonneg.mpr h
  have hr : 0 < |x|+A := by positivity
  have hn : ∀ c, 0 ≤ F p (|x|-A) c := by intro c; unfold F W; positivity
  exact (add_pos (add_pos_of_nonneg_of_pos (add_nonneg (hn (|y|-B)) (hn (|y|+B)))
    (F_pos p hr (|y|-B))) (F_pos p hr (|y|+B))).ne' ((abs_E _ _ _ _).mpr he)

lemma regular_box {A B x y : ℝ} (hx : |x| < A) : Regular A B x y 0 := by
  have h := abs_lt.mp hx
  have hm : x-A ≠ 0 := by linarith
  have hp : x+A ≠ 0 := by linarith
  unfold Regular Q
  repeat' first | constructor | positivity

lemma column_form (A B x y : ℝ) :
    E p A B x y = (F p (A+x) (B-y) + F p (A+x) (B+y)) -
      (F p (A-x) (B-y) + F p (A-x) (B+y)) := by
  unfold E
  rw [show x-A = -(A-x) by ring, show y-B = -(B-y) by ring,
      add_comm x A, add_comm y B]
  simp only [neg_F, F_neg]
  ring

lemma forced {A B x y : ℝ} (hp : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (hx' : x < A) (hy' : y < B) (h : (B-y)*(B+y) ≤ (A-x)*(A+x)) :
    E p A B x y < 0 := by
  rw [column_form, sub_neg]
  exact column hp (sub_pos.mpr hx') (by linarith) (sub_pos.mpr hy') (by linarith) h

/-- Compare the products of the distances to opposite sides. -/
theorem on_axis {A B x y : ℝ} (hp : 0 < p) (ha : 0 < A) (hb : 0 < B)
    (ex : E p A B x y = 0) (ey : E p B A y x = 0) : x = 0 ∨ y = 0 := by
  by_contra! h
  have hx := inside ha ex
  have hy := inside hb ey
  have hx' := abs_pos.mpr h.1
  have hy' := abs_pos.mpr h.2
  rcases le_total ((B-|y|)*(B+|y|)) ((A-|x|)*(A+|x|)) with hle|hle
  · exact (forced hp hx' hy' hx hy hle).ne ((abs_E _ _ _ _).mpr ex)
  · exact (forced hp hy' hx' hy hx hle).ne ((abs_E _ _ _ _).mpr ey)

lemma axis_signed {A B x : ℝ} (ha : 0 < A) :
    E p A B x 0 = 0 ↔ x = 0 ∨ Root p A B |x| := by
  by_cases h : x = 0
  · simp [h, center_line]
  rw [or_iff_right h, ← abs_E, abs_zero, column_form, sub_zero, add_zero]
  have hp := abs_pos.mpr h
  constructor
  · intro e
    have hi : |x| < A := by
      have hE : E p A B |x| 0 = 0 := by rw [column_form, sub_zero, add_zero]; exact e
      simpa using inside ha hE
    exact ⟨hp,hi,by unfold diff; linarith⟩
  · intro r
    have e := r.2.2
    unfold diff at e
    linarith

/-- Classification for arbitrary positive half-sides. -/
theorem classify {A B x y z : ℝ} (hp : 0 < p) (ha : 0 < A) (hb : 0 < B) :
    ZeroField p A B x y z ↔ z = 0 ∧
      ((x = 0 ∧ y = 0) ∨ (Root p A B |x| ∧ y = 0) ∨ (x = 0 ∧ Root p B A |y|)) := by
  rw [planar hp]
  constructor
  · rintro ⟨hz,_,ex,ey⟩
    refine ⟨hz,?_⟩
    rcases on_axis hp ha hb ex ey with rfl|rfl
    · rcases (axis_signed hb).mp ey with h|h
      · exact Or.inl ⟨rfl,h⟩
      · exact Or.inr (Or.inr ⟨rfl,h⟩)
    · rcases (axis_signed ha).mp ex with h|h
      · exact Or.inl ⟨h,rfl⟩
      · exact Or.inr (Or.inl ⟨h,rfl⟩)
  · rintro ⟨hz,⟨rfl,rfl⟩|⟨h,rfl⟩|⟨rfl,h⟩⟩
    · exact ⟨hz,regular_box (by simpa using ha),center_line _ _ _,center_line _ _ _⟩
    · exact ⟨hz,regular_box h.2.1,(axis_signed ha).mpr (Or.inr h),center_line _ _ _⟩
    · exact ⟨hz,regular_box (by simpa using ha),center_line _ _ _,(axis_signed hb).mpr (Or.inr h)⟩

end Riesz
