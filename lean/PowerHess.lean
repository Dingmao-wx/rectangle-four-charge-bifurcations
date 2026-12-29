import PowerLimit

noncomputable section
open Filter Set Topology
namespace Riesz

variable {p A B x y : ℝ}

lemma pair_bend (p t i j k : ℝ) (hb : 0 < B) :
    bend p t (-B) 0 i j k + bend p t B 0 i j k =
    2*p*(-G p t B*i^2+(p*W p (t^2+B^2)+G p t B)*j^2-W p (t^2+B^2)*k^2) := by
  have h : 0 < t^2+B^2 := by positivity
  unfold bend curv dot Q G
  simp only [neg_sq,zero_mul,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
  field_simp
  ring

def axialG (p A B x : ℝ) := G p (A-x) B + G p (A+x) B
def axialW (p A B x : ℝ) := W p ((A-x)^2+B^2) + W p ((A+x)^2+B^2)

lemma hess_x (p A x i j k : ℝ) (hb : 0 < B) :
    Hess p A B x 0 0 i j k = 2*p*(-axialG p A B x*i^2+
      (p*axialW p A B x+axialG p A B x)*j^2-axialW p A B x*k^2) := by
  have h : Regular A B x 0 0 := by
    unfold Regular Q
    simp only [zero_sub,zero_add,neg_sq]
    repeat' first | constructor | positivity
  rw [hess_expand p i j k h, zero_sub,zero_add,add_assoc
    (bend p (x-A) (-B) 0 i j k + bend p (x-A) B 0 i j k),
    pair_bend _ _ _ _ _ hb,pair_bend _ _ _ _ _ hb]
  unfold axialG axialW G
  rw [sub_sq_comm x A,add_comm x A]
  ring

lemma hess_swap (p A B x y i j k : ℝ) :
    Hess p A B x y 0 i j k = Hess p B A y x 0 j i k := by
  have h : line p A B x y 0 i j k = line p B A y x 0 j i k := by
    funext t
    unfold line V Q
    rw [add_comm ((x+t*i-A)^2) ((y+t*j-B)^2),add_comm ((x+t*i-A)^2) ((y+t*j+B)^2),
        add_comm ((x+t*i+A)^2) ((y+t*j-B)^2),add_comm ((x+t*i+A)^2) ((y+t*j+B)^2)]
    ring
  unfold Hess
  rw [h]

/-- On either side of the center the axial and vertical directions are
negative, and the transverse in-plane direction is positive. -/
theorem hess_branch (hp : 0 < p) (hb : 0 < B) (h : Root p A B |x|) :
    ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧
      ∀ i j k : ℝ, Hess p A B x 0 0 i j k = -r*i^2+s*j^2-t*k^2 := by
  have hg : 0 < axialG p A B x := by
    have he := h.curvature hp hb
    rcases abs_choice x with hx|hx
    · rw [hx] at he
      exact he
    · rw [hx,sub_neg_eq_add,← sub_eq_add_neg,add_comm] at he
      exact he
  have hw : 0 < axialW p A B x :=
    add_pos (W_pos p (by positivity)) (W_pos p (by positivity))
  refine ⟨2*p*axialG p A B x,2*p*(p*axialW p A B x+axialG p A B x),
    2*p*axialW p A B x,by positivity,by positivity,by positivity,?_⟩
  intro i j k
  rw [hess_x _ _ _ _ _ _ hb]
  ring

theorem hess_off_center (hp : 0 < p) (ha : 0 < A) (hb : 0 < B)
    (h : ZeroField p A B x y 0) (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧
      ((y = 0 ∧ ∀ i j k : ℝ, Hess p A B x y 0 i j k = -r*i^2+s*j^2-t*k^2) ∨
       (x = 0 ∧ ∀ i j k : ℝ, Hess p A B x y 0 i j k = -r*j^2+s*i^2-t*k^2)) := by
  rcases ((classify hp ha hb).mp h).2 with ⟨rfl,rfl⟩|⟨hr,rfl⟩|⟨rfl,hr⟩
  · simp at hn
  · obtain ⟨r,s,t,h1,h2,h3,he⟩ := hess_branch hp hb hr
    exact ⟨r,s,t,h1,h2,h3,Or.inl ⟨rfl,he⟩⟩
  · obtain ⟨r,s,t,h1,h2,h3,he⟩ := hess_branch hp ha hr
    refine ⟨r,s,t,h1,h2,h3,Or.inr ⟨rfl,?_⟩⟩
    intro i j k
    rw [hess_swap,he]

theorem hess_center (hp : 0 < p) (ha : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ 0 < (p+1)*A^2-1 ∧
      (∀ i j k : ℝ, Hess p A 1 0 0 0 i j k =
        c*(((p+1)*A^2-1)*i^2 + (p+1-A^2)*j^2 - (A^2+1)*k^2)) ∧
      (0 < p+1-A^2 ↔ A < threshold p) ∧
      (p+1-A^2 = 0 ↔ A = threshold p) ∧
      (p+1-A^2 < 0 ↔ threshold p < A) := by
  have hA : 0 < A := by linarith
  have h1 : 0 < A^2+1 := by positivity
  have hw := W_pos p h1
  refine ⟨4*p*W p (A^2+1)/(A^2+1),by positivity,
    by nlinarith [show 0 < p*A^2 by positivity],?_,?_,?_,?_⟩
  · intro i j k
    rw [hess_x _ _ _ _ _ _ one_pos]
    unfold axialG axialW G
    rw [sub_zero,add_zero,one_pow]
    field_simp
    ring
  · rw [sub_pos,threshold,Real.lt_sqrt hA.le]
  · rw [sub_eq_zero,← threshold_sq hp,eq_comm,sq_eq_sq₀ hA.le (threshold_pos hp).le]
  · rw [sub_neg,threshold,Real.sqrt_lt (by positivity) hA.le]

end Riesz
