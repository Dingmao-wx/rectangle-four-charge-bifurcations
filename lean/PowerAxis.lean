import PowerBase

noncomputable section
open Filter Set Topology
namespace Riesz

def Root (p A B s : ℝ) : Prop := 0 < s ∧ s < A ∧ diff p A B s = 0

variable {p A B s t : ℝ}

lemma N_zero (p A B : ℝ) :
    N p A B 0 = (A^2+B^2)*((p+1)*A^2-B^2) := by unfold N; ring

lemma N_lt (hp : 0 < p) (hs : 0 ≤ s) (hst : s < t) (ht : t < A) (B : ℝ) :
    N p A B (t^2) < N p A B (s^2) := by
  have h : 0 < A^2-t^2 := by nlinarith
  have h' : A^2-t^2 < A^2-s^2 := by nlinarith
  unfold N
  have h1 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h' h.le (by decide : (2:ℕ) ≠ 0))
    (show 0 < p+1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left h'.le (show 0 ≤ (p+4)*B^2 by positivity)
  linarith

lemma S_zero (ha : 0 < A) (hb : 0 < B) (p : ℝ) :
    S p A B 0 = 2*((p+1)*A^2-B^2)/(A*(A^2+B^2)) := by
  have h : 0 < A^2+B^2 := by positivity
  unfold S
  rw [D_prod, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), N_zero]
  field_simp
  ring

lemma dL_on (p : ℝ) (hb : 0 < B) (hs : s < A) {x : ℝ} (hx : x ∈ Icc 0 s) :
    HasDerivAt (L p A B) (S p A B x) x :=
  dL p hb (by linarith [hx.2]) (by linarith [hx.1,hx.2])

lemma cont_L (p : ℝ) (hb : 0 < B) (hs : s < A) :
    ContinuousOn (L p A B) (Icc 0 s) :=
  fun _ hx => (dL_on p hb hs hx).continuousAt.continuousWithinAt

lemma zero_between (ha : 0 < A) (hb : 0 < B)
    (hs : 0 ≤ s) (hst : s < t) (ht : t < A) (he : L p A B s = L p A B t) :
    ∃ c ∈ Ioo s t, N p A B (c^2) = 0 := by
  obtain ⟨c,hc,ec⟩ := exists_hasDerivAt_eq_zero (f' := S p A B) hst
    ((cont_L p hb ht).mono (Icc_subset_Icc hs le_rfl)) he
    (fun _ hu => dL_on p hb ht ⟨by linarith [hu.1],hu.2.le⟩)
  have h := D_pos (show 0 < A-c by linarith [hc.2]) (by linarith [hc.1]) B
  unfold S at ec
  rw [div_eq_zero_iff, or_iff_left h.ne', mul_eq_zero, or_iff_right (by positivity : 2*A ≠ 0)] at ec
  exact ⟨c,hc,ec⟩

@[simp] lemma L_zero (p A B : ℝ) : L p A B 0 = 0 := by simp [L]

lemma Root.log_eq (h : Root p A B s) : L p A B s = 0 :=
  (diff_sign p B (sub_pos.mpr h.2.1) (by linarith [h.1,h.2.1])).2.1.mp h.2.2

lemma Root.crit (hb : 0 < B) (h : Root p A B s) :
    ∃ c ∈ Ioo 0 s, N p A B (c^2) = 0 :=
  zero_between (h.1.trans h.2.1) hb le_rfl h.1 h.2.1 (by rw [L_zero,h.log_eq])

lemma Root.signs (hp : 0 < p) (hb : 0 < B) (h : Root p A B s) :
    B^2 < (p+1)*A^2 ∧ S p A B s < 0 := by
  have ha := h.1.trans h.2.1
  obtain ⟨c,hc,ec⟩ := h.crit hb
  have hl := N_lt hp le_rfl hc.1 (hc.2.trans h.2.1) B
  rw [ec, zero_pow (by decide : 2 ≠ 0), N_zero, mul_pos_iff_of_pos_left (by positivity), sub_pos] at hl
  have hr := N_lt hp hc.1.le hc.2 h.2.1 B
  rw [ec] at hr
  exact ⟨hl,div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hr)
    (D_pos (sub_pos.mpr h.2.1) (add_pos ha h.1) B)⟩

lemma Root.not_lt (hp : 0 < p) (hb : 0 < B) (h : Root p A B s) (g : Root p A B t) :
    ¬s < t := by
  intro hst
  obtain ⟨c,hc,ec⟩ := h.crit hb
  obtain ⟨d,hd,ed⟩ := zero_between (h.1.trans h.2.1) hb h.1.le hst g.2.1
    (h.log_eq.trans g.log_eq.symm)
  have hn := N_lt hp hc.1.le (hc.2.trans hd.1) (hd.2.trans g.2.1) B
  rw [ec,ed] at hn
  exact lt_irrefl _ hn

lemma Root.unique (hp : 0 < p) (hb : 0 < B) (h : Root p A B s) (g : Root p A B t) :
    s = t := le_antisymm (le_of_not_gt (g.not_lt hp hb h)) (le_of_not_gt (h.not_lt hp hb g))

lemma Root.curvature (hp : 0 < p) (hb : 0 < B) (h : Root p A B s) :
    0 < G p (A-s) B + G p (A+s) B := by
  have e := (dL_raw p hb (sub_pos.mpr h.2.1) (add_pos (h.1.trans h.2.1) h.1)).unique
    (dL p hb (sub_pos.mpr h.2.1) (add_pos (h.1.trans h.2.1) h.1))
  have hf := sub_eq_zero.mp h.2.2
  have hl := e.trans_lt (h.signs hp hb).2
  rw [hf, ← sub_div, div_lt_iff₀ (F_pos p (add_pos (h.1.trans h.2.1) h.1) B), zero_mul] at hl
  linarith

lemma root_before (ha : 0 < A) (hb : 0 < B) (h : B^2 < (p+1)*A^2)
    (ht : 0 < t) (ht' : t ≤ A) (hn : diff p A B t < 0) :
    ∃ s, Root p A B s ∧ s < t := by
  have hd := dL p hb (show 0 < A-0 by simpa) (by simpa)
  have hs : 0 < S p A B 0 := by
    rw [S_zero ha hb]
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr h)) (by positivity)
  have he := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hs)
  obtain ⟨x, hx, hxt, hx'⟩ := (he.and ((eventually_lt_nhds ht).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin)).exists
  change 0 < x at hx'
  simp only [zero_add,L_zero,sub_zero,smul_eq_mul,mem_Ioi] at hx
  have hl : 0 < L p A B x := (mul_pos_iff_of_pos_left (inv_pos.mpr hx')).mp hx
  have hp := (diff_sign p B (show 0 < A-x by linarith) (add_pos ha hx')).1.mpr hl
  have hc : ContinuousOn (diff p A B) (Icc x t) :=
    fun u _ => (d_diff p A u hb).continuousAt.continuousWithinAt
  obtain ⟨s,hm,eq⟩ := intermediate_value_Icc' hxt.le hc
    (show (0 : ℝ) ∈ Icc (diff p A B t) (diff p A B x) from ⟨hn.le,hp.le⟩)
  have hst := hm.2.lt_of_ne (by intro e; rw [e] at eq; exact hn.ne eq)
  exact ⟨s,⟨hx'.trans_le hm.1,hst.trans_le ht',eq⟩,hst⟩

theorem root_iff (hp : 0 < p) (ha : 0 < A) (hb : 0 < B) :
    (∃ s, Root p A B s) ↔ B^2 < (p+1)*A^2 := by
  constructor
  · rintro ⟨_,h⟩
    exact (h.signs hp hb).1
  · intro h
    have hn : diff p A B A < 0 := by
      unfold diff
      rw [sub_neg,sub_self,show F p 0 B = 0 by simp [F]]
      exact F_pos p (add_pos ha ha) B
    obtain ⟨s,hs,_⟩ := root_before ha hb h ha le_rfl hn
    exact ⟨s,hs⟩

end Riesz
