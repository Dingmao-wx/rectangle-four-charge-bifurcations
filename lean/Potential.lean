import Kernel

noncomputable section
namespace Rectangle

def Q (x y z : ℝ) := x^2 + y^2 + z^2
def R (q : ℝ) := (Real.sqrt q)⁻¹
def W (q : ℝ) := (q * Real.sqrt q)⁻¹

/-- All four squared distances must be positive. -/
def Regular (A B x y z : ℝ) : Prop :=
  0 < Q (x-A) (y-B) z ∧ 0 < Q (x-A) (y+B) z ∧
  0 < Q (x+A) (y-B) z ∧ 0 < Q (x+A) (y+B) z

/-- The potential of the four unit charges. -/
def V (A B x y z : ℝ) :=
  R (Q (x-A) (y-B) z) + R (Q (x-A) (y+B) z) +
  R (Q (x+A) (y-B) z) + R (Q (x+A) (y+B) z)

/-- Vanishing of the three coordinate derivatives away from the charges. -/
def ZeroField (A B x y z : ℝ) : Prop :=
  Regular A B x y z ∧
  deriv (fun t => V A B t y z) x = 0 ∧
  deriv (fun t => V A B x t z) y = 0 ∧
  deriv (fun t => V A B x y t) z = 0

def E (A B x y : ℝ) :=
  F (x-A) (y-B) + F (x-A) (y+B) + F (x+A) (y-B) + F (x+A) (y+B)

lemma radial {g : ℝ → ℝ} {t x : ℝ} (hg : HasDerivAt g (2*t) x) (hp : 0 < g x) :
    HasDerivAt (fun s => R (g s)) (-(t * W (g x))) x := by
  have hs := Real.sqrt_pos.mpr hp
  unfold R W
  convert (hg.sqrt hp.ne').inv hs.ne' using 1
  rw [Real.sq_sqrt hp.le]
  field_simp
  ring

lemma along_x {x c d : ℝ} (h : 0 < Q (x+c) d 0) :
    HasDerivAt (fun t => R (Q (t+c) d 0)) (-F (x+c) d) x := by
  have hg : HasDerivAt (fun t => Q (t+c) d 0) (2*(x+c)) x := by
    simpa [Q] using (((((hasDerivAt_id' x).add_const c).pow 2).add_const (d^2)).add_const ((0:ℝ)^2))
  simpa only [Q, W, F, K, div_eq_mul_inv, ne_eq, zero_pow, OfNat.ofNat_ne_zero,
    not_false_eq_true, add_zero] using radial hg h

lemma dx {A B x y : ℝ} (h : Regular A B x y 0) :
    deriv (fun t => V A B t y 0) x = -E A B x y := by
  unfold Regular at h
  simp only [sub_eq_add_neg] at h
  have hd := (((along_x h.1).add (along_x h.2.1)).add (along_x h.2.2.1)).add (along_x h.2.2.2)
  simpa only [V, E, sub_eq_add_neg, neg_add] using hd.deriv

lemma dy {A B x y : ℝ} (h : Regular A B x y 0) :
    deriv (fun t => V A B x t 0) y = -E B A y x := by
  have eq : (fun t => V A B x t 0) = (fun t => V B A t x 0) := by
    funext t
    unfold V Q
    rw [add_comm ((x-A)^2) ((t-B)^2), add_comm ((x-A)^2) ((t+B)^2),
        add_comm ((x+A)^2) ((t-B)^2), add_comm ((x+A)^2) ((t+B)^2)]
    ring
  rw [eq]
  apply dx
  unfold Regular Q at *
  rw [add_comm ((y-B)^2) ((x-A)^2), add_comm ((y+B)^2) ((x-A)^2),
      add_comm ((y-B)^2) ((x+A)^2), add_comm ((y+B)^2) ((x+A)^2)]
  exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩

lemma along_z {x y z : ℝ} (h : 0 < Q x y z) :
    HasDerivAt (fun t => R (Q x y t)) (-(z * W (Q x y z))) z := by
  apply radial _ h
  change HasDerivAt (fun s => x^2 + y^2 + s^2) (2*z) z
  simpa using (((hasDerivAt_id' z).pow 2).const_add (x^2+y^2))

lemma W_pos {q : ℝ} (hq : 0 < q) : 0 < W q := by unfold W; positivity

lemma dz {A B x y z : ℝ} (h : Regular A B x y z) :
    deriv (fun t => V A B x y t) z = 0 ↔ z = 0 := by
  have hd := (((along_z h.1).add (along_z h.2.1)).add (along_z h.2.2.1)).add (along_z h.2.2.2)
  have hp := add_pos (add_pos (add_pos (W_pos h.1) (W_pos h.2.1)) (W_pos h.2.2.1)) (W_pos h.2.2.2)
  unfold V
  rw [hd.deriv, ← neg_add, ← neg_add, ← neg_add, neg_eq_zero,
      ← mul_add, ← mul_add, ← mul_add, mul_eq_zero, or_iff_left hp.ne']

theorem planar {A B x y z : ℝ} : ZeroField A B x y z ↔
    z = 0 ∧ Regular A B x y 0 ∧ E A B x y = 0 ∧ E B A y x = 0 := by
  constructor
  · rintro ⟨h,hx,hy,hz⟩
    have eq := (dz h).mp hz
    subst z
    rw [dx h, neg_eq_zero] at hx
    rw [dy h, neg_eq_zero] at hy
    exact ⟨rfl,h,hx,hy⟩
  · rintro ⟨rfl,h,hx,hy⟩
    exact ⟨h, by rw [dx h, hx, neg_zero], by rw [dy h, hy, neg_zero], (dz h).mpr rfl⟩

end Rectangle
