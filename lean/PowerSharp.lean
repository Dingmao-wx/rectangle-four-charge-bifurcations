import PowerLimit

noncomputable section
open Filter Set Topology
namespace Riesz

variable {p : ℝ}

lemma pair_limit (f : ℝ → ℝ → ℝ) (b : ℝ)
    (hc : ContinuousAt (fun x : ℝ × ℝ => f x.1 x.2) (b,0)) (w : ℝ → ℝ)
    (hw : Tendsto w (𝓝[<] b) (𝓝 0)) :
    Tendsto (fun a => f a (w a ^ 2)) (𝓝[<] b) (𝓝 (f b 0)) := by
  have hi : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hw2 : Tendsto (fun a => w a ^ 2) (𝓝[<] b) (𝓝 0) := by
    simpa using hw.pow 2
  exact hc.tendsto.comp (hi.prodMk_nhds hw2)

lemma limit_ratio (hp : 0 < p) (w : ℝ → ℝ)
    (ht : Tendsto (fun a => H p a (w a ^ 2)) (𝓝[<] (threshold p))
      (𝓝 (H p (threshold p) 0))) :
    Tendsto (fun a => -6/((1+a^2)*H p a (w a ^ 2))) (𝓝[<] (threshold p))
      (𝓝 (3*(p+2)/((p+1)*(p+6)))) := by
  have hi : Tendsto (fun a : ℝ => a) (𝓝[<] (threshold p)) (𝓝 (threshold p)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun a => (1+a^2)*H p a (w a ^ 2)) (𝓝[<] (threshold p))
      (𝓝 ((1+threshold p ^ 2)*H p (threshold p) 0)) :=
    (tendsto_const_nhds.add (hi.pow 2)).mul ht
  have hne : (1+threshold p ^ 2)*H p (threshold p) 0 ≠ 0 :=
    mul_ne_zero (by positivity) (H_neg hp).ne
  rw [← limit_value hp]
  exact tendsto_const_nhds.div hm hne

theorem asymptotic (hp : 0 < p) :
    Tendsto (fun a => short p a ^ 2 / (p+1-a^2)) (𝓝[<] (threshold p))
      (𝓝 (3*(p+2)/((p+1)*(p+6)))) := by
  obtain ⟨w,hw,ew⟩ := intermediate_point hp
  have ht := pair_limit (H p) (threshold p) (H_cont hp) w hw
  apply (limit_ratio hp w ht).congr'
  filter_upwards [below hp, ew, ht.eventually (gt_mem_nhds (H_neg hp))] with a ha h ha'
  have he : 0 < p+1-a^2 := sub_pos.mpr ((Real.lt_sqrt ha.1.le).mp ha.2)
  exact ratio_eq h ha' he

theorem coulomb_limit :
    Tendsto (fun a => short 1 a ^ 2 / (2-a^2)) (𝓝[<] (Real.sqrt 2))
      (𝓝 (9/14)) := by
  have h := asymptotic (p := 1) one_pos
  norm_num [threshold] at h
  exact h

end Riesz
