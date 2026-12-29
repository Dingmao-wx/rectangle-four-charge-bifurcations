import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Tauto

noncomputable section
open Filter Set Topology
namespace Riesz

def R (p q : ℝ) := q ^ (-p/2)
def W (p q : ℝ) := q ^ (-p/2-1)
def F (p t c : ℝ) := t * W p (t^2+c^2)
def G (p t c : ℝ) := W p (t^2+c^2) * (1 - (p+2)*t^2/(t^2+c^2))

variable {p A B s t : ℝ}

lemma W_pos (p : ℝ) {q : ℝ} (hq : 0 < q) : 0 < W p q := Real.rpow_pos_of_pos hq _
lemma F_pos (p : ℝ) (ht : 0 < t) (c : ℝ) : 0 < F p t c :=
  mul_pos ht (W_pos _ (by positivity))

lemma dW {g : ℝ → ℝ} {d : ℝ} (p : ℝ) (hg : HasDerivAt g d t) (h : 0 < g t) :
    HasDerivAt (fun u => W p (g u)) (d*(-p/2-1)*(W p (g t)/g t)) t := by
  unfold W
  rw [← Real.rpow_sub_one h.ne']
  exact hg.rpow_const (Or.inl h.ne')

lemma dF (p t : ℝ) (hb : 0 < B) :
    HasDerivAt (fun x => F p x B) (G p t B) t := by
  have h : HasDerivAt (fun x => x^2+B^2) (2*t) t := by
    simpa using (((hasDerivAt_id' t).pow 2).add_const (B^2))
  have hp : 0 < t^2+B^2 := by positivity
  unfold F G
  convert (hasDerivAt_id' t).mul (dW p h hp) using 1
  dsimp
  ring

def diff (p A B s : ℝ) := F p (A-s) B - F p (A+s) B
def L (p A B s : ℝ) := Real.log (F p (A-s) B) - Real.log (F p (A+s) B)

def N (p A B q : ℝ) := (p+1)*(A^2-q)^2 + (p+4)*B^2*(A^2-q) -
  4*A^2*B^2 - B^4

def D (A B q : ℝ) := (A^2-q)*((A^2-q-B^2)^2+4*A^2*B^2)
def S (p A B s : ℝ) := 2*A*N p A B (s^2)/D A B (s^2)

lemma D_prod (A B s : ℝ) :
    D A B (s^2) = (A-s)*(A+s)*((A-s)^2+B^2)*((A+s)^2+B^2) := by
  unfold D
  ring

lemma D_pos (hl : 0 < A-s) (hr : 0 < A+s) (B : ℝ) : 0 < D A B (s^2) := by
  rw [D_prod]
  positivity

lemma dL_raw (p : ℝ) (hb : 0 < B) (hl : 0 < A-s) (hr : 0 < A+s) :
    HasDerivAt (L p A B)
      (G p (A-s) B * (-1) / F p (A-s) B - G p (A+s) B * 1 / F p (A+s) B) s := by
  have l := (dF p (A-s) hb).comp s ((hasDerivAt_id' s).const_sub A)
  have r := (dF p (A+s) hb).comp s ((hasDerivAt_id' s).const_add A)
  exact (l.log (F_pos p hl B).ne').sub (r.log (F_pos p hr B).ne')

lemma dL (p : ℝ) (hb : 0 < B) (hl : 0 < A-s) (hr : 0 < A+s) :
    HasDerivAt (L p A B) (S p A B s) s := by
  have wl := W_pos p (show 0 < (A-s)^2+B^2 by positivity)
  have wr := W_pos p (show 0 < (A+s)^2+B^2 by positivity)
  convert dL_raw p hb hl hr using 1
  unfold S G F
  rw [D_prod]
  field_simp
  unfold N
  ring

lemma d_diff (p A s : ℝ) (hb : 0 < B) :
    HasDerivAt (diff p A B) (G p (A-s) B * (-1) - G p (A+s) B * 1) s := by
  exact ((dF p (A-s) hb).comp s ((hasDerivAt_id' s).const_sub A)).sub
    ((dF p (A+s) hb).comp s ((hasDerivAt_id' s).const_add A))

lemma diff_sign (p B : ℝ) (hl : 0 < A-s) (hr : 0 < A+s) :
    (0 < diff p A B s ↔ 0 < L p A B s) ∧
    (diff p A B s = 0 ↔ L p A B s = 0) ∧
    (diff p A B s < 0 ↔ L p A B s < 0) := by
  have l := F_pos p hl B
  have r := F_pos p hr B
  unfold diff L
  rw [sub_pos, sub_pos, sub_eq_zero, sub_eq_zero, sub_neg, sub_neg,
    Real.log_lt_log_iff l r, Real.log_lt_log_iff r l]
  exact ⟨Iff.rfl,⟨congrArg _, fun h => Real.log_injOn_pos l r h⟩,Iff.rfl⟩

end Riesz
