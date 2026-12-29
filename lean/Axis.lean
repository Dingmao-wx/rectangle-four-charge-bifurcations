import Kernel

noncomputable section
namespace Rectangle

def P (A B q : ℝ) := (A^2-q)^2 * (2*A^2+2*q+3*B^2) - B^6

def Root (A B s : ℝ) : Prop := 0 < s ∧ s < A ∧ P A B (s^2) = 0

lemma F_sq {t : ℝ} (ht : 0 < t) (B : ℝ) :
    F t B ^ 2 = t^2 / (t^2+B^2)^3 := by
  unfold F K
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

lemma F_pos {t : ℝ} (ht : 0 < t) (B : ℝ) : 0 < F t B := by
  unfold F K
  positivity

theorem axis_test {A s : ℝ} (hs : 0 < s) (h : s < A) (B : ℝ) :
    F (A-s) B = F (A+s) B ↔ Root A B s := by
  have hl := sub_pos.mpr h
  have hr : 0 < A+s := by linarith
  have ha := hs.trans h
  rw [← sq_eq_sq₀ (F_pos hl B).le (F_pos hr B).le, F_sq hl, F_sq hr,
    div_eq_div_iff (by positivity) (by positivity), ← sub_eq_zero]
  have e : (A-s)^2 * ((A+s)^2+B^2)^3 - (A+s)^2 * ((A-s)^2+B^2)^3 =
      (4*A*s) * P A B (s^2) := by unfold P; ring
  rw [e, mul_eq_zero]
  simp [Root, hs, h, (show 4*A*s ≠ 0 by positivity)]

lemma P_zero (A B : ℝ) : P A B 0 = (2*A^2-B^2)*(A^2+B^2)^2 := by unfold P; ring

lemma P_anti {A : ℝ} (ha : 0 < A) (B : ℝ) : StrictAntiOn (P A B) (Set.Icc 0 (A^2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold P; fun_prop)
  intro q hq
  rw [interior_Icc] at hq
  have hd : HasDerivAt (P A B) (-2*(A^2-q)*(A^2+3*q+3*B^2)) q := by
    have e := hasDerivAt_id' q
    convert (((((e.const_sub (A^2)).pow 2).mul
      (((e.const_mul 2).const_add (2*A^2)).add_const (3*B^2)))).sub_const (B^6)) using 1
    dsimp
    ring
  rw [hd.deriv]
  have h1 := sub_pos.mpr hq.2
  have h2 := hq.1
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h1) (by positivity)

lemma Root.unique {A B s t : ℝ} (hs : Root A B s) (ht : Root A B t) : s = t := by
  apply (sq_eq_sq₀ hs.1.le ht.1.le).mp
  apply (P_anti (hs.1.trans hs.2.1) B).injOn
  · exact ⟨sq_nonneg _, (pow_le_pow_left₀ hs.1.le hs.2.1.le 2)⟩
  · exact ⟨sq_nonneg _, (pow_le_pow_left₀ ht.1.le ht.2.1.le 2)⟩
  · rw [hs.2.2, ht.2.2]

theorem root_iff {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    (∃ s, Root A B s) ↔ B^2 < 2*A^2 := by
  have h0 : 0 < P A B 0 ↔ B^2 < 2*A^2 := by
    rw [P_zero, mul_pos_iff_of_pos_right (by positivity), sub_pos]
  constructor
  · rintro ⟨s,hs⟩
    apply h0.mp
    have h := P_anti ha B (Set.left_mem_Icc.mpr (sq_nonneg A))
      ⟨sq_nonneg s, pow_le_pow_left₀ hs.1.le hs.2.1.le 2⟩ (pow_pos hs.1 2)
    rwa [hs.2.2] at h
  · intro h
    have hp := h0.mpr h
    have hn : P A B (A^2) < 0 := by simpa [P] using (pow_pos hb 6)
    have hc : ContinuousOn (P A B) (Set.Icc 0 (A^2)) := by unfold P; fun_prop
    obtain ⟨q,hq,eq⟩ := intermediate_value_Icc' (sq_nonneg A) hc
      (show (0 : ℝ) ∈ Set.Icc (P A B (A^2)) (P A B 0) from ⟨hn.le,hp.le⟩)
    have hq0 : 0 < q := hq.1.lt_of_ne (by intro he; rw [← he] at eq; exact hp.ne' eq)
    have hqA : q < A^2 := hq.2.lt_of_ne (by intro he; rw [he] at eq; exact hn.ne eq)
    exact ⟨Real.sqrt q, Real.sqrt_pos.mpr hq0, (Real.sqrt_lt hq.1 ha.le).mpr hqA,
      by rw [Real.sq_sqrt hq.1, eq]⟩

end Rectangle
