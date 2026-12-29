import Geometry
import Mathlib.Tactic.Tauto

noncomputable section
namespace Rectangle

abbrev Point := ℝ × ℝ × ℝ
def zeros (a : ℝ) : Set Point := {p | ZeroField a 1 p.1 p.2.1 p.2.2}

def three (s : ℝ) : Set Point := {(0,0,0), (s,0,0), (-s,0,0)}
def five (s t : ℝ) : Set Point := insert (0,t,0) (insert (0,-t,0) (three s))

lemma card_three {s : ℝ} (hs : 0 < s) : (three s).ncard = 3 := by
  have h : s ≠ -s := by linarith
  unfold three
  rw [Set.ncard_insert_of_not_mem (by
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
        simp [hs.ne,hs.ne']),
      Set.ncard_pair (by simp [h])]

lemma card_five {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : (five s t).ncard = 5 := by
  have h : t ≠ -t := by linarith
  unfold five three
  rw [Set.ncard_insert_of_not_mem (by simp [h,ht.ne',hs.ne]),
      Set.ncard_insert_of_not_mem (by simp [ht.ne',hs.ne])]
  change (three s).ncard + 1 + 1 = 5
  rw [card_three hs]

lemma root_abs {A B s : ℝ} (h : Root A B s) (x : ℝ) :
    Root A B |x| ↔ x = s ∨ x = -s := by
  rw [← abs_eq h.1.le]
  exact ⟨fun hx => hx.unique h, fun he => he.symm ▸ h⟩

lemma exact_five {a s t : ℝ} (ha : 0 < a) (hs : Root a 1 s) (ht : Root 1 a t) :
    zeros a = five s t := by
  ext ⟨x,y,z⟩
  change ZeroField a 1 x y z ↔ _
  rw [classify ha one_pos, root_abs hs, root_abs ht]
  simp only [five, three, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

lemma exact_three {a s : ℝ} (ha : 0 < a) (hs : Root a 1 s) (hn : ¬ ∃ t, Root 1 a t) :
    zeros a = three s := by
  ext ⟨x,y,z⟩
  change ZeroField a 1 x y z ↔ _
  have hy : ¬Root 1 a |y| := fun h => hn ⟨_,h⟩
  rw [classify ha one_pos, root_abs hs]
  simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

/-- A two-sided estimate at the collision with the origin. -/
theorem collapse {a t : ℝ} (ha : 1 ≤ a) (ht : Root 1 a t) :
    4*(2-a^2) ≤ 14*t^2 ∧ 5*t^2 ≤ 9*(2-a^2) := by
  have ha' : 0 < a := by linarith
  have h1 : 1 ≤ a^2 := by nlinarith
  have h2 : a^2 < 2 := by
    simpa using (root_iff one_pos ha').mp ⟨t, ht⟩
  have hq : t^2 ≤ 1 := by nlinarith [ht.1, ht.2.1]
  let d := 2+3*a^2+(1-t^2)*(3*a^2+2*t^2)
  have hd : 5 ≤ d := by
    unfold d
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3*a^2+2*t^2 by positivity)]
  have hu : d ≤ 14 := by
    unfold d
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3*a^2-2+2*t^2 by nlinarith)]
  have e : t^2*d = (2-a^2)*(1+a^2)^2 := by
    have hr := ht.2.2
    unfold P at hr
    unfold d
    linear_combination -hr
  have hl : 4 ≤ (1+a^2)^2 := by nlinarith
  have hh : (1+a^2)^2 ≤ 9 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg t),
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h2.le)]
  · nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg t),
      mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h2.le)]

/-- Locations, unique implicit radii and exact counts, including equality. -/
theorem bifurcation (a : ℝ) (ha : 1 ≤ a) :
    ∃ s, Root a 1 s ∧ (∀ u, Root a 1 u → u = s) ∧
      (a < Real.sqrt 2 → ∃ t, Root 1 a t ∧ (∀ u, Root 1 a u → u = t) ∧
        zeros a = five s t ∧ (zeros a).ncard = 5 ∧
        4*(2-a^2) ≤ 14*t^2 ∧ 5*t^2 ≤ 9*(2-a^2)) ∧
      (Real.sqrt 2 ≤ a → (¬ ∃ t, Root 1 a t) ∧ zeros a = three s ∧ (zeros a).ncard = 3) := by
  have hp : 0 < a := by linarith
  obtain ⟨s,hs⟩ := (root_iff hp one_pos).mpr (by nlinarith)
  have hy : (∃ t, Root 1 a t) ↔ a < Real.sqrt 2 := by
    rw [root_iff one_pos hp, Real.lt_sqrt hp.le, one_pow, mul_one]
  refine ⟨s,hs,fun _ h => h.unique hs,?_,?_⟩
  · intro h
    obtain ⟨t,ht⟩ := hy.mpr h
    have he := exact_five hp hs ht
    exact ⟨t,ht,fun _ r => r.unique ht,he,by rw [he,card_five hs.1 ht.1],collapse ha ht⟩
  · intro h
    have hn := mt hy.mp (not_lt.mpr h)
    have he := exact_three hp hs hn
    exact ⟨hn,he,by rw [he,card_three hs.1]⟩

theorem count (a : ℝ) (ha : 1 ≤ a) :
    (zeros a).ncard = if a < Real.sqrt 2 then 5 else 3 := by
  obtain ⟨_,_,_,h₁,h₂⟩ := bifurcation a ha
  split_ifs with h
  · obtain ⟨_,_,_,_,hc,_⟩ := h₁ h
    exact hc
  · exact (h₂ (le_of_not_gt h)).2.2

end Rectangle
