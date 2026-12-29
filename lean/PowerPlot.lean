import PowerCount

noncomputable section
open Filter Set Topology
namespace Riesz

def rho (p s : ℝ) := Real.exp (Real.log ((1+s)/(1-s))/(1+p/2))

theorem plot_iff {p a s : ℝ} (hp : 0 < p) (hs : 0 < s) (hl : s < 1) :
    Root p 1 a s ↔ a^2 = 4*s/(rho p s - 1) - (1-s)^2 := by
  have l := sub_pos.mpr hl
  have r := add_pos one_pos hs
  have dl : 0 < (1-s)^2+a^2 := by positivity
  have dr : 0 < (1+s)^2+a^2 := by positivity
  have k : 0 < 1+p/2 := by positivity
  have hr : 1 < rho p s := by
    unfold rho
    rw [← Real.log_lt_log_iff one_pos (Real.exp_pos _),Real.log_one,Real.log_exp]
    exact div_pos (Real.log_pos ((lt_div_iff₀ l).mpr (by linarith))) k
  have he : L p 1 a s = 0 ↔ ((1+s)^2+a^2)/((1-s)^2+a^2) = rho p s := by
    have inj : ((1+s)^2+a^2)/((1-s)^2+a^2) = rho p s ↔
        Real.log (((1+s)^2+a^2)/((1-s)^2+a^2)) = Real.log (rho p s) :=
      ⟨congrArg _,fun h => Real.log_injOn_pos (div_pos dr dl) (zero_lt_one.trans hr) h⟩
    rw [inj]
    unfold L F W rho
    rw [Real.log_mul l.ne' (Real.rpow_pos_of_pos dl _).ne',
      Real.log_mul r.ne' (Real.rpow_pos_of_pos dr _).ne',Real.log_rpow dl,Real.log_rpow dr,
      Real.log_div dr.ne' dl.ne',Real.log_exp,Real.log_div r.ne' l.ne',eq_div_iff k.ne']
    constructor <;> intro e <;> linarith only [e]
  unfold Root
  rw [and_iff_right hs,and_iff_right hl,(diff_sign p a l r).2.1,he,
    div_eq_iff dl.ne',eq_sub_iff_add_eq,eq_div_iff (sub_pos.mpr hr).ne']
  constructor <;> intro e <;> linarith only [e]

end Riesz
