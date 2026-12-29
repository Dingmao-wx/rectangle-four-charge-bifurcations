import Potential
import Axis

noncomputable section
namespace Rectangle

lemma neg_F (t c : ℝ) : F (-t) c = -F t c := by simp [F,K,neg_div]
lemma F_neg (t c : ℝ) : F t (-c) = F t c := by simp [F]

lemma neg_x (A B x y : ℝ) : E A B (-x) y = -E A B x y := by
  unfold E
  rw [show -x-A = -(x+A) by ring, show -x+A = -(x-A) by ring]
  simp only [neg_F]
  ring

lemma neg_y (A B x y : ℝ) : E A B x (-y) = E A B x y := by
  unfold E
  rw [show -y-B = -(y+B) by ring, show -y+B = -(y-B) by ring]
  simp only [F_neg]
  ring

lemma abs_E (A B x y : ℝ) : E A B |x| |y| = 0 ↔ E A B x y = 0 := by
  rcases abs_choice x with hx|hx <;> rcases abs_choice y with hy|hy <;>
    simp only [hx, hy, neg_x, neg_y, neg_eq_zero]

lemma center_line (A B y : ℝ) : E A B 0 y = 0 := by
  have h := neg_x A B 0 y
  rw [neg_zero] at h
  linarith

lemma inside {A B x y : ℝ} (ha : 0 < A) (he : E A B x y = 0) : |x| < A := by
  by_contra! h
  have hl := sub_nonneg.mpr h
  have hr : 0 < |x|+A := by positivity
  have hn : ∀ c, 0 ≤ F (|x|-A) c := by intro c; unfold F K; positivity
  exact (add_pos (add_pos_of_nonneg_of_pos (add_nonneg (hn (|y|-B)) (hn (|y|+B)))
    (F_pos hr (|y|-B))) (F_pos hr (|y|+B))).ne' ((abs_E _ _ _ _).mpr he)

lemma regular_box {A B x y : ℝ} (hx : |x| < A) : Regular A B x y 0 := by
  have h := abs_lt.mp hx
  have hm : x-A ≠ 0 := by linarith
  have hp : x+A ≠ 0 := by linarith
  unfold Regular Q
  repeat' first | constructor | positivity

lemma column_form (A B x y : ℝ) :
    E A B x y = (F (A+x) (B-y) + F (A+x) (B+y)) -
      (F (A-x) (B-y) + F (A-x) (B+y)) := by
  unfold E
  rw [show x-A = -(A-x) by ring, show y-B = -(B-y) by ring,
      add_comm x A, add_comm y B]
  simp only [neg_F, F_neg]
  ring

lemma forced {A B x y : ℝ} (hx : 0 < x) (hx' : x < A) (hy' : y < B)
    (h : B-y ≤ A-x) : E A B x y < 0 := by
  rw [column_form, sub_neg]
  exact column (sub_pos.mpr hx') (by linarith) (sub_nonneg.mpr hy'.le) h (B+y)

/-- The comparison uses the two *nearest* side distances. -/
theorem on_axis {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B)
    (ex : E A B x y = 0) (ey : E B A y x = 0) : x = 0 ∨ y = 0 := by
  by_contra! h
  have hx := inside ha ex
  have hy := inside hb ey
  rcases le_total (B-|y|) (A-|x|) with hle|hle
  · exact (forced (abs_pos.mpr h.1) hx hy hle).ne ((abs_E _ _ _ _).mpr ex)
  · exact (forced (abs_pos.mpr h.2) hy hx hle).ne ((abs_E _ _ _ _).mpr ey)

lemma axis_signed {A B x : ℝ} (ha : 0 < A) :
    E A B x 0 = 0 ↔ x = 0 ∨ Root A B |x| := by
  by_cases h : x = 0
  · simp [h, center_line]
  rw [or_iff_right h, ← abs_E, abs_zero, column_form, sub_zero, add_zero]
  have hp := abs_pos.mpr h
  constructor
  · intro e
    have hi : |x| < A := by
      have hE : E A B |x| 0 = 0 := by rw [column_form, sub_zero, add_zero]; exact e
      simpa using inside ha hE
    exact (axis_test hp hi B).mp (by linarith)
  · intro r
    linarith [(axis_test hp r.2.1 B).mpr r]

/-- Classification for arbitrary positive half-sides. -/
theorem classify {A B x y z : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ZeroField A B x y z ↔ z = 0 ∧
      ((x = 0 ∧ y = 0) ∨ (Root A B |x| ∧ y = 0) ∨ (x = 0 ∧ Root B A |y|)) := by
  rw [planar]
  constructor
  · rintro ⟨hz,_,ex,ey⟩
    refine ⟨hz,?_⟩
    rcases on_axis ha hb ex ey with rfl|rfl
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

end Rectangle
