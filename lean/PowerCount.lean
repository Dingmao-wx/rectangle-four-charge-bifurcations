import PowerGeometry
import Mathlib.Tactic.Tauto

noncomputable section
namespace Riesz

variable {p : ℝ}

abbrev Point := ℝ × ℝ × ℝ
def zeros (p a : ℝ) : Set Point := {u | ZeroField p a 1 u.1 u.2.1 u.2.2}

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

lemma root_abs {A B s : ℝ} (hp : 0 < p) (hb : 0 < B) (h : Root p A B s) (x : ℝ) :
    Root p A B |x| ↔ x = s ∨ x = -s := by
  rw [← abs_eq h.1.le]
  exact ⟨fun hx => hx.unique hp hb h, fun he => he.symm ▸ h⟩

lemma exact_five {a s t : ℝ} (hp : 0 < p) (ha : 0 < a) (hs : Root p a 1 s) (ht : Root p 1 a t) :
    zeros p a = five s t := by
  ext ⟨x,y,z⟩
  change ZeroField p a 1 x y z ↔ _
  rw [classify hp ha one_pos, root_abs hp one_pos hs, root_abs hp ha ht]
  simp only [five, three, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

lemma exact_three {a s : ℝ} (hp : 0 < p) (ha : 0 < a) (hs : Root p a 1 s) (hn : ¬ ∃ t, Root p 1 a t) :
    zeros p a = three s := by
  ext ⟨x,y,z⟩
  change ZeroField p a 1 x y z ↔ _
  have hy : ¬Root p 1 a |y| := fun h => hn ⟨_,h⟩
  rw [classify hp ha one_pos, root_abs hp one_pos hs]
  simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto


theorem short_iff {a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    (∃ t, Root p 1 a t) ↔ a < Real.sqrt (p+1) := by
  rw [root_iff hp one_pos ha, Real.lt_sqrt ha.le, one_pow, mul_one]

/-- All positive real powers, including the equality case at the threshold. -/
theorem bifurcation (p a : ℝ) (hp : 0 < p) (ha : 1 ≤ a) :
    ∃ s, Root p a 1 s ∧ (∀ u, Root p a 1 u → u = s) ∧
      (a < Real.sqrt (p+1) → ∃ t, Root p 1 a t ∧ (∀ u, Root p 1 a u → u = t) ∧
        zeros p a = five s t ∧ (zeros p a).ncard = 5) ∧
      (Real.sqrt (p+1) ≤ a → (¬ ∃ t, Root p 1 a t) ∧
        zeros p a = three s ∧ (zeros p a).ncard = 3) := by
  have ha' : 0 < a := by linarith
  have hr : (1:ℝ)^2 < (p+1)*a^2 := by nlinarith [show 0 < p*a^2 by positivity]
  obtain ⟨s,hs⟩ := (root_iff hp ha' one_pos).mpr hr
  have hy := short_iff hp ha'
  refine ⟨s,hs,fun _ h => h.unique hp one_pos hs,?_,?_⟩
  · intro h
    obtain ⟨t,ht⟩ := hy.mpr h
    have he := exact_five hp ha' hs ht
    exact ⟨t,ht,fun _ r => r.unique hp ha' ht,he,by rw [he,card_five hs.1 ht.1]⟩
  · intro h
    have hn := mt hy.mp (not_lt.mpr h)
    have he := exact_three hp ha' hs hn
    exact ⟨hn,he,by rw [he,card_three hs.1]⟩

theorem count (p a : ℝ) (hp : 0 < p) (ha : 1 ≤ a) :
    (zeros p a).ncard = if a < Real.sqrt (p+1) then 5 else 3 := by
  obtain ⟨_,_,_,h₁,h₂⟩ := bifurcation p a hp ha
  split_ifs with h
  · obtain ⟨_,_,_,_,hc⟩ := h₁ h
    exact hc
  · exact (h₂ (le_of_not_gt h)).2.2

end Riesz
