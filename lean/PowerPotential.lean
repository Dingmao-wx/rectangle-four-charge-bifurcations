import PowerBase

noncomputable section
open Filter Set Topology
namespace Riesz

def Q (x y z : ℝ) := x^2+y^2+z^2
def dot (x y z i j k : ℝ) := x*i+y*j+z*k
def Regular (A B x y z : ℝ) : Prop :=
  0 < Q (x-A) (y-B) z ∧ 0 < Q (x-A) (y+B) z ∧
  0 < Q (x+A) (y-B) z ∧ 0 < Q (x+A) (y+B) z

def V (p A B x y z : ℝ) :=
  R p (Q (x-A) (y-B) z) + R p (Q (x-A) (y+B) z) +
  R p (Q (x+A) (y-B) z) + R p (Q (x+A) (y+B) z)

/-- Restrict the actual potential to a line through the evaluation point. -/
def line (p A B x y z i j k t : ℝ) :=
  V p A B (x+t*i) (y+t*j) (z+t*k)

def ZeroField (p A B x y z : ℝ) : Prop :=
  Regular A B x y z ∧
  deriv (line p A B x y z 1 0 0) 0 = 0 ∧
  deriv (line p A B x y z 0 1 0) 0 = 0 ∧
  deriv (line p A B x y z 0 0 1) 0 = 0

def Hess (p A B x y z i j k : ℝ) := deriv (deriv (line p A B x y z i j k)) 0

def ray (q d n t : ℝ) := q + 2*d*t + n*t^2
def vel (p q d n t : ℝ) := -p * ((d+n*t) * W p (ray q d n t))
def curv (p q d n : ℝ) := p * W p q * ((p+2)*d^2/q - n)

lemma dray (q d n t : ℝ) : HasDerivAt (ray q d n) (2*(d+n*t)) t := by
  have h := hasDerivAt_id' t
  convert (((h.const_mul (2*d)).const_add q).add ((h.pow 2).const_mul n)) using 1
  dsimp
  ring

lemma dterm (p q d n t : ℝ) (h : 0 < ray q d n t) :
    HasDerivAt (fun u => R p (ray q d n u)) (vel p q d n t) t := by
  unfold R vel W
  convert (dray q d n t).rpow_const (p := -p/2) (Or.inl h.ne') using 1
  ring

lemma dvel (p q d n : ℝ) (h : 0 < q) :
    HasDerivAt (vel p q d n) (curv p q d n) 0 := by
  have hq : 0 < ray q d n 0 := by simpa [ray]
  convert ((((hasDerivAt_id' (0:ℝ)).const_mul n).const_add d).mul
    (dW p (dray q d n 0) hq)).const_mul (-p) using 1
  simp only [ray,curv,mul_zero,add_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true]
  ring

def site (p x y z i j k t : ℝ) :=
  R p (ray (Q x y z) (dot x y z i j k) (Q i j k) t)
def flow (p x y z i j k : ℝ) := vel p (Q x y z) (dot x y z i j k) (Q i j k)
def bend (p x y z i j k : ℝ) := curv p (Q x y z) (dot x y z i j k) (Q i j k)

lemma line_expand (p A B x y z i j k : ℝ) :
    line p A B x y z i j k = fun t =>
      site p (x-A) (y-B) z i j k t + site p (x-A) (y+B) z i j k t +
      site p (x+A) (y-B) z i j k t + site p (x+A) (y+B) z i j k t := by
  funext t
  unfold line V site ray Q dot
  congr 1
  · congr 1
    · congr 1 <;> congr 1 <;> ring
    · congr 1; ring
  · congr 1; ring

variable {A B x y z : ℝ}

lemma site_near (p i j k : ℝ) (h : 0 < Q x y z) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (site p x y z i j k) (flow p x y z i j k t) t := by
  have hc := (dray (Q x y z) (dot x y z i j k) (Q i j k) 0).continuousAt
  have hp : 0 < ray (Q x y z) (dot x y z i j k) (Q i j k) 0 := by simpa [ray]
  filter_upwards [hc.eventually (lt_mem_nhds hp)] with t ht
  exact dterm p _ _ _ t ht

lemma line_near (p i j k : ℝ) (h : Regular A B x y z) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (line p A B x y z i j k)
      (flow p (x-A) (y-B) z i j k t + flow p (x-A) (y+B) z i j k t +
       flow p (x+A) (y-B) z i j k t + flow p (x+A) (y+B) z i j k t) t := by
  rw [line_expand]
  filter_upwards [site_near p i j k h.1,site_near p i j k h.2.1,
    site_near p i j k h.2.2.1,site_near p i j k h.2.2.2] with t h1 h2 h3 h4
  exact ((h1.add h2).add h3).add h4

theorem hess_expand (p i j k : ℝ) (h : Regular A B x y z) :
    Hess p A B x y z i j k =
      bend p (x-A) (y-B) z i j k + bend p (x-A) (y+B) z i j k +
      bend p (x+A) (y-B) z i j k + bend p (x+A) (y+B) z i j k := by
  unfold Hess
  have aux : ∀ u v, 0 < Q u v z → HasDerivAt (flow p u v z i j k) (bend p u v z i j k) 0 :=
    fun u v hu => dvel _ _ _ _ hu
  apply HasDerivAt.deriv
  apply ((((aux _ _ h.1).add (aux _ _ h.2.1)).add (aux _ _ h.2.2.1)).add
    (aux _ _ h.2.2.2)).congr_of_eventuallyEq
  filter_upwards [line_near p i j k h] with t ht using ht.deriv

def E (p A B x y : ℝ) :=
  F p (x-A) (y-B) + F p (x-A) (y+B) + F p (x+A) (y-B) + F p (x+A) (y+B)

lemma dx (p : ℝ) (h : Regular A B x y 0) :
    deriv (line p A B x y 0 1 0 0) 0 = -p*E p A B x y := by
  rw [(line_near p 1 0 0 h).self_of_nhds.deriv]
  simp [flow,vel,dot,ray,Q,E,F,mul_add]

lemma dy (p : ℝ) (h : Regular A B x y 0) :
    deriv (line p A B x y 0 0 1 0) 0 = -p*E p B A y x := by
  rw [(line_near p 0 1 0 h).self_of_nhds.deriv]
  simp only [flow,vel,dot,ray,Q,E,F,mul_zero,mul_one,zero_mul,zero_add,add_zero,zero_pow,
    OfNat.ofNat_ne_zero,not_false_eq_true]
  rw [add_comm ((x-A)^2) ((y-B)^2),add_comm ((x-A)^2) ((y+B)^2),
      add_comm ((x+A)^2) ((y-B)^2),add_comm ((x+A)^2) ((y+B)^2)]
  ring

lemma dz {p : ℝ} (hp : 0 < p) (h : Regular A B x y z) :
    deriv (line p A B x y z 0 0 1) 0 = 0 ↔ z = 0 := by
  rw [(line_near p 0 0 1 h).self_of_nhds.deriv]
  have hw := add_pos (add_pos (add_pos (W_pos p h.1) (W_pos p h.2.1))
    (W_pos p h.2.2.1)) (W_pos p h.2.2.2)
  simp only [flow,vel,dot,ray,mul_zero,mul_one,zero_add,add_zero,zero_pow,
    OfNat.ofNat_ne_zero,not_false_eq_true,← mul_add]
  simp [mul_eq_zero,hp.ne',hw.ne']

theorem planar {p : ℝ} (hp : 0 < p) : ZeroField p A B x y z ↔
    z = 0 ∧ Regular A B x y 0 ∧ E p A B x y = 0 ∧ E p B A y x = 0 := by
  unfold ZeroField
  constructor
  · rintro ⟨h,hx,hy,hz⟩
    have eq := (dz hp h).mp hz
    subst z
    rw [dx p h, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hp.ne')] at hx
    rw [dy p h, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hp.ne')] at hy
    exact ⟨rfl,h,hx,hy⟩
  · rintro ⟨rfl,h,hx,hy⟩
    exact ⟨h, by rw [dx p h,hx,mul_zero], by rw [dy p h,hy,mul_zero], (dz hp h).mpr rfl⟩

end Riesz
