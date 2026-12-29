import PowerCount

noncomputable section
open Filter Set Topology
namespace Riesz

variable {p a t : ℝ}

def threshold (p : ℝ) := Real.sqrt (p+1)
lemma threshold_pos (hp : 0 < p) : 0 < threshold p := by unfold threshold; positivity
lemma threshold_sq (hp : 0 < p) : threshold p ^ 2 = p+1 :=
  Real.sq_sqrt (by positivity)

open Classical in
def short (p a : ℝ) := if h : ∃ s, Root p 1 a s then h.choose else 0

lemma short_root (hp : 0 < p) (ha : 0 < a) (h : a < threshold p) :
    Root p 1 a (short p a) := by
  have he := (short_iff hp ha).mpr h
  unfold short
  rw [dif_pos he]
  exact he.choose_spec

lemma below (hp : 0 < p) :
    ∀ᶠ a in 𝓝[<] (threshold p), 0 < a ∧ a < threshold p :=
  ((eventually_gt_nhds (threshold_pos hp)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

lemma at_threshold (hp : 0 < p) (ht : 0 < t) (ht' : t < 1) :
    diff p 1 (threshold p) t < 0 := by
  have hb := threshold_pos hp
  apply (diff_sign _ _ (sub_pos.mpr ht') (add_pos one_pos ht)).2.2.mpr
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ (S p 1 (threshold p)) ht
    (cont_L p hb ht') (fun _ hx => dL_on p hb ht' (Ioo_subset_Icc_self hx))
  have hn := N_lt hp le_rfl hc.1 (hc.2.trans ht') (threshold p)
  rw [zero_pow (by decide : 2 ≠ 0),N_zero,threshold_sq hp,one_pow,mul_one,
      sub_self,mul_zero] at hn
  have hs : S p 1 (threshold p) c < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hn)
      (D_pos (by linarith [hc.2]) (by linarith [hc.1]) _)
  rw [he,L_zero,sub_zero,sub_zero,div_lt_iff₀ ht,zero_mul] at hs
  exact hs

lemma diff_cont (p A t : ℝ) (ha : 0 < a) :
    ContinuousAt (fun b => diff p A b t) a := by
  have h : ∀ x : ℝ, ContinuousAt (fun b => F p x b) a := by
    intro x
    unfold F W
    exact continuousAt_const.mul
      ((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const (Or.inl (by dsimp; positivity)))
  exact (h _).sub (h _)

theorem merging (hp : 0 < p) : Tendsto (short p) (𝓝[<] (threshold p)) (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [below hp] with a ha
    exact hb.trans (short_root hp ha.1 ha.2).1
  · intro b hb
    let d := min b (1/2)
    have hd : 0 < d := lt_min hb (by norm_num)
    have hd1 : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have he := (diff_cont p 1 d (threshold_pos hp)).eventually
      (gt_mem_nhds (at_threshold hp hd hd1))
    filter_upwards [below hp, he.filter_mono nhdsWithin_le_nhds] with a ha hn
    have r := short_root hp ha.1 ha.2
    obtain ⟨s,hs,hsd⟩ := root_before one_pos ha.1 (r.signs hp ha.1).1 hd hd1.le hn
    rw [r.unique hp ha.1 hs]
    exact hsd.trans_le (min_le_left _ _)

def C (p a : ℝ) := 2*(p+1-a^2)/(1+a^2)
def J (a q : ℝ) := -(1+a^2)^2+(1-q)*(q+2*a^2-2)
def H (p a q : ℝ) :=
  2*((-2*(p+1)-(p+4)*a^2+(p+1)*q)*(1+a^2)-(p+1-a^2)*J a q) /
    ((1+a^2)*D 1 a q)

/-- Exact divided difference of the slope in the squared coordinate. -/
lemma slope_split (p a : ℝ) (ht : 0 < t) (ht' : t < 1) :
    S p 1 a t = C p a + t^2 * H p a (t^2) := by
  have hD := D_pos (sub_pos.mpr ht') (add_pos one_pos ht) a
  have h : 0 < 1+a^2 := by positivity
  unfold S C H
  field_simp
  unfold N D J
  ring

lemma H_value (hp : 0 < p) :
    H p (threshold p) 0 = -2*(p+1)*(p+6)/(p+2)^2 := by
  unfold H D J
  rw [threshold_sq hp]
  have h : 0 < (1-0-(p+1))^2+4*(1:ℝ)^2*(p+1) := by positivity
  field_simp
  ring

def adjusted (p a t w : ℝ) :=
  L p 1 a w - C p a*w + C p a/t^2*w^3

lemma adjustment (ha : 0 < a) (ht : Root p 1 a t) :
    ∃ w ∈ Ioo 0 t, H p a (w^2)*t^2 = -3*C p a := by
  have hd : ∀ w ∈ Icc 0 t, HasDerivAt (adjusted p a t)
      (S p 1 a w-C p a+C p a/t^2*(3*w^2)) w := by
    intro w hw
    have u := hasDerivAt_id' w
    convert (((dL_on p ha ht.2.1 hw).sub (u.const_mul (C p a))).add
      ((u.pow 3).const_mul (C p a/t^2))) using 1
    dsimp
    ring
  have ht0 := ht.1
  have he : adjusted p a t 0 = adjusted p a t t := by
    unfold adjusted
    rw [ht.log_eq,L_zero]
    field_simp
    ring
  obtain ⟨w,hw,ew⟩ := exists_hasDerivAt_eq_zero
    (f' := fun u => S p 1 a u-C p a+C p a/t^2*(3*u^2)) ht.1
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) he
    (fun _ hu => hd _ (Ioo_subset_Icc_self hu))
  rw [slope_split p a hw.1 (hw.2.trans ht.2.1)] at ew
  have hw0 := hw.1
  refine ⟨w,hw,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hw0.ne')
  field_simp at ew
  linarith

lemma intermediate_point (hp : 0 < p) :
    ∃ w : ℝ → ℝ, Tendsto w (𝓝[<] (threshold p)) (𝓝 0) ∧
      ∀ᶠ a in 𝓝[<] (threshold p), H p a (w a ^ 2)*short p a ^ 2 = -3*C p a := by
  have he : ∀ a : ℝ, ∃ w : ℝ, 0 < a ∧ a < threshold p →
      w ∈ Ioo 0 (short p a) ∧ H p a (w^2)*short p a ^ 2 = -3*C p a := by
    intro a
    by_cases ha : 0 < a ∧ a < threshold p
    · obtain ⟨w,hw,ew⟩ := adjustment ha.1 (short_root hp ha.1 ha.2)
      exact ⟨w,fun _ => ⟨hw,ew⟩⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose w hw using he
  refine ⟨w,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (merging hp)
    ?_ ?_,?_⟩
  · filter_upwards [below hp] with a ha using (hw a ha).1.1.le
  · filter_upwards [below hp] with a ha using (hw a ha).1.2.le
  · filter_upwards [below hp] with a ha using (hw a ha).2

lemma H_cont (hp : 0 < p) :
    ContinuousAt (fun x : ℝ × ℝ => H p x.1 x.2) (threshold p,0) := by
  have ht := threshold_pos hp
  unfold H J D
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  change (1+threshold p ^ 2)*D 1 (threshold p) 0 ≠ 0
  have hd : 0 < D 1 (threshold p) 0 := by
    unfold D
    rw [sub_zero]
    positivity
  positivity


lemma H_neg (hp : 0 < p) : H p (threshold p) 0 < 0 := by
  rw [H_value hp]
  have hp1 : 0 < p+1 := by positivity
  have hp2 : 0 < p+2 := by positivity
  have hp6 : 0 < p+6 := by positivity
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp1) hp6) (pow_pos hp2 2)

lemma limit_value (hp : 0 < p) : -6/((1+threshold p ^ 2)*H p (threshold p) 0) =
      3*(p+2)/((p+1)*(p+6)) := by
  rw [H_value hp,threshold_sq hp]
  field_simp
  ring

lemma ratio_eq {p a w t : ℝ} (h : H p a (w^2)*t^2 = -3*C p a)
    (hn : H p a (w^2) < 0) (he : 0 < p+1-a^2) :
    -6/((1+a^2)*H p a (w^2)) = t^2/(p+1-a^2) := by
  have hm : (1+a^2)*H p a (w^2) ≠ 0 := mul_ne_zero (by positivity) hn.ne
  rw [div_eq_div_iff hm he.ne']
  unfold C at h
  field_simp at h
  linarith only [h]

end Riesz
