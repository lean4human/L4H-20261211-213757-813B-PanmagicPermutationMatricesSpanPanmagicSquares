import Mathlib

theorem char_eq_exp_pow {n : ℕ} [NeZero n] (k : ZMod n) :
    ZMod.stdAddChar k = (Complex.exp (2 * Real.pi * Complex.I / n)) ^ k.val := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

def certToZMod {n : ℕ} [NeZero n] (σ : Fin n → Fin n) : ZMod n → ZMod n :=
  ZMod.finEquiv n ∘ σ ∘ (ZMod.finEquiv n).symm
