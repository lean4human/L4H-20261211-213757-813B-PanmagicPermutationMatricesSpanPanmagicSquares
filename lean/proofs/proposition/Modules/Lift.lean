import Switch
open Finset

noncomputable def digitLow (m g : ℕ) (x : ZMod (m*g)) : ZMod m := x.val

noncomputable def digitHigh (m g : ℕ) (x : ZMod (m*g)) : ZMod g := x.val / m

noncomputable def digitJoin (m g : ℕ) (x : ZMod m) (y : ZMod g) : ZMod (m*g) := x.val + (m : ZMod (m*g)) * y.val

theorem digit_join_low (m g : ℕ) [NeZero m] [NeZero g] (x : ZMod m) (y : ZMod g) :
    digitLow m g (digitJoin m g x y) = x := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  have hlt : x.val + m*y.val < m*g := by
    have hx := x.val_lt

    have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt y.val_lt)
    rw [Nat.mul_succ] at h
    omega
  unfold digitLow digitJoin
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem digit_join_val (m g : ℕ) [NeZero m] [NeZero g] (x : ZMod m) (y : ZMod g) :
    (digitJoin m g x y).val = x.val + m*y.val := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  have hlt : x.val + m*y.val < m*g := by
    have hx := x.val_lt
    have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt y.val_lt)
    rw [Nat.mul_succ] at h
    omega
  unfold digitJoin
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt]

theorem digit_join_high (m g : ℕ) [NeZero m] [NeZero g] (x : ZMod m) (y : ZMod g) :
    digitHigh m g (digitJoin m g x y) = y := by
  unfold digitHigh
  rw [digit_join_val]
  rw [Nat.add_comm, Nat.mul_add_div (NeZero.pos m), Nat.div_eq_of_lt x.val_lt, add_zero, ZMod.natCast_zmod_val]

theorem digit_join_split (m g : ℕ) [NeZero m] [NeZero g] (x : ZMod (m*g)) :
    digitJoin m g (digitLow m g x) (digitHigh m g x) = x := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  have hj : x.val/m < g := (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by simpa only [Nat.mul_comm g m] using x.val_lt)
  unfold digitJoin digitLow digitHigh
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hj, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

noncomputable def digitEquiv (m g : ℕ) [NeZero m] [NeZero g] : ZMod (m*g) ≃ ZMod m × ZMod g where
  toFun x := (digitLow m g x, digitHigh m g x)
  invFun x := digitJoin m g x.1 x.2
  left_inv := digit_join_split m g
  right_inv := by intro x; exact Prod.ext (digit_join_low m g x.1 x.2) (digit_join_high m g x.1 x.2)

noncomputable def digitLift (m g : ℕ) (f : ZMod m → ZMod m) (x : ZMod (m*g)) : ZMod (m*g) :=
  digitJoin m g (f (digitLow m g x)) (2*digitHigh m g x)

theorem digit_low_hom (m g : ℕ) [NeZero m] [NeZero g] (x : ZMod (m*g)) :
    digitLow m g x = ZMod.castHom (dvd_mul_right m g) (ZMod m) x := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rfl

noncomputable def digitEmbed (m g : ℕ) [NeZero g] : ZMod g →+ ZMod (m*g) :=
  ZMod.lift g ⟨(AddMonoidHom.mulLeft (m : ZMod (m*g))).comp (Int.castAddHom (ZMod (m*g))), by
    change (m : ZMod (m*g)) * ((g:ℤ):ZMod (m*g)) = 0
    push_cast
    rw [← Nat.cast_mul,ZMod.natCast_self]⟩

theorem digit_embed_natCast (m g : ℕ) [NeZero g] (z : ℕ) :
    digitEmbed m g (z : ZMod g) = (m : ZMod (m*g)) * (z : ZMod (m*g)) := by
  unfold digitEmbed
  rw [show (z : ZMod g) = ((z:ℤ):ZMod g) by push_cast; rfl, ZMod.lift_coe]
  simp

theorem digit_embed_injective (m g : ℕ) [NeZero m] [NeZero g] : Function.Injective (digitEmbed m g) := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  intro x y h
  have hx := ZMod.natCast_zmod_val x
  have hy := ZMod.natCast_zmod_val y
  rw [← hx,← hy,digit_embed_natCast,digit_embed_natCast] at h
  have h' : ((m*x.val : ℕ) : ZMod (m*g)) = ((m*y.val : ℕ) : ZMod (m*g)) := by push_cast; exact h
  have hval := congrArg ZMod.val h'
  rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos m)),ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left y.val_lt (NeZero.pos m))] at hval
  exact ZMod.val_injective g (Nat.eq_of_mul_eq_mul_left (NeZero.pos m) hval)

theorem digit_join_embed (m g : ℕ) [NeZero g] (x : ZMod m) (y : ZMod g) :
    digitJoin m g x y = (x.val : ZMod (m*g)) + digitEmbed m g y := by
  unfold digitJoin
  rw [← digit_embed_natCast m g y.val, ZMod.natCast_zmod_val]

theorem digit_lift_panperm (m g : ℕ) [NeZero m] [NeZero g] (f : ZMod m → ZMod m)
    (hf : PanPerm f) (h2 : IsUnit (2 : ZMod g)) (h3 : IsUnit (3 : ZMod g)) : PanPerm (digitLift m g f) := by
  rw [panperm_iff_shifts] at hf ⊢
  intro t ht X Y hXY
  let x := digitLow m g X
  let y := digitHigh m g X
  let x' := digitLow m g Y
  let y' := digitHigh m g Y
  have hX : digitJoin m g x y = X := digit_join_split m g X
  have hY : digitJoin m g x' y' = Y := digit_join_split m g Y
  have hL := congrArg (digitLow m g) hXY
  simp only [digit_low_hom, map_add,map_mul] at hL
  simp only [← digit_low_hom m g] at hL
  simp only [digitLift,digit_join_low] at hL
  have ht' : ValidShift (digitLow m g t) := by
    rw [digit_low_hom]
    rcases ht with rfl | rfl | rfl <;> simp [ValidShift]
  have hxx : x = x' := by
    apply hf _ ht'
    exact hL
  change digitJoin m g (f x) (2*y)+t*X = digitJoin m g (f x') (2*y')+t*Y at hXY
  rw [← hX,← hY,hxx] at hXY
  simp only [digit_join_embed] at hXY
  have hcancel : digitEmbed m g (2*y)+t*digitEmbed m g y = digitEmbed m g (2*y')+t*digitEmbed m g y' := by
    linear_combination hXY
  rcases ht with rfl | rfl | rfl
  · simp only [zero_mul,add_zero] at hcancel
    have hy := digit_embed_injective m g hcancel
    have hy' := injective_mul_of_unit h2 hy
    rw [← hX,← hY,hxx,hy']
  · simp only [one_mul,← map_add] at hcancel
    have hy := digit_embed_injective m g hcancel
    have hy' := injective_mul_of_unit h3 (show (3:ZMod g)*y = 3*y' by linear_combination hy)
    rw [← hX,← hY,hxx,hy']
  · simp only [neg_one_mul,← map_neg,← map_add] at hcancel
    have hy := digit_embed_injective m g hcancel
    have hy' : y=y' := by linear_combination hy
    rw [← hX,← hY,hxx,hy']

theorem digit_embed_char (m g : ℕ) [NeZero m] [NeZero g] (a : ZMod m) :
    ZMod.stdAddChar (digitEmbed g m a) = ZMod.stdAddChar a := by
  let _ : NeZero (g*m) := ⟨Nat.mul_ne_zero (NeZero.ne g) (NeZero.ne m)⟩
  have ha := ZMod.natCast_zmod_val a
  rw [← ha, digit_embed_natCast, ← Nat.cast_mul]
  rw [show ((g*a.val : ℕ) : ZMod (g*m)) = ((g*a.val : ℕ) : ℤ) by push_cast; rfl,
      show (a.val : ZMod m) = ((a.val : ℕ) : ℤ) by push_cast; rfl]
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hg : (g : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne g
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

theorem digit_lift_char (m g : ℕ) [NeZero m] [NeZero g] (a : ZMod m) (x : ZMod (m*g)) :
    ZMod.stdAddChar ((g : ZMod (m*g)) * (a.val : ZMod (m*g)) * x) = ZMod.stdAddChar (a * digitLow m g x) := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  have hX := ZMod.natCast_zmod_val x
  conv_lhs => rw [← hX]
  have ha := ZMod.natCast_zmod_val a
  conv_rhs => rw [← ha]
  unfold digitLow
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  rw [show ((g*a.val*x.val : ℕ) : ZMod (m*g)) = ((g*a.val*x.val : ℕ) : ℤ) by push_cast; rfl,
      show ((a.val*x.val : ℕ) : ZMod m) = ((a.val*x.val : ℕ) : ℤ) by push_cast; rfl]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hg : (g : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne g
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

theorem digit_lift_coeff (m g : ℕ) [NeZero m] [NeZero g] (f : ZMod m → ZMod m) (a b : ZMod m) :
    (∑ x : ZMod (m*g), ZMod.stdAddChar ((g : ZMod (m*g))*(a.val : ZMod (m*g))*x +
      (g : ZMod (m*g))*(b.val : ZMod (m*g))*digitLift m g f x)) =
      (g : ℂ) * ∑ x : ZMod m, ZMod.stdAddChar (a*x+b*f x) := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  simp_rw [AddChar.map_add_eq_mul,digit_lift_char]
  simp only [digitLift,digit_join_low]
  have hsum := Fintype.sum_equiv (digitEquiv m g) (fun x => ZMod.stdAddChar (a*digitLow m g x)*ZMod.stdAddChar (b*f (digitLow m g x)))
    (fun x : ZMod m × ZMod g => ZMod.stdAddChar (a*x.1)*ZMod.stdAddChar (b*f x.1)) (fun _ => rfl)
  rw [hsum,Fintype.sum_prod_type]
  simp [ZMod.card, Finset.mul_sum]

theorem digit_scaled_injective (m g : ℕ) [NeZero m] [NeZero g] :
    Function.Injective (fun a : ZMod m => (g : ZMod (m*g)) * (a.val : ZMod (m*g))) := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  intro a b hab
  have h' := congrArg ZMod.val hab
  dsimp only at h'

  rw [← Nat.cast_mul, ← Nat.cast_mul] at h'
  have ha : g*a.val < m*g := by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left a.val_lt (NeZero.pos g)
  have hb : g*b.val < m*g := by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left b.val_lt (NeZero.pos g)
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h'
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left (NeZero.pos g) h')

theorem digit_scaled_neg (m g : ℕ) [NeZero m] [NeZero g] (a : ZMod m) :
    (g : ZMod (m*g)) * ((-a).val : ZMod (m*g)) = -((g : ZMod (m*g)) * (a.val : ZMod (m*g))) := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  apply ZMod.injective_stdAddChar
  have h := digit_lift_char m g (-a) 1
  have h' := digit_lift_char m g a 1
  have hh : digitLow m g (1 : ZMod (m*g)) = 1 := by rw [digit_low_hom]; simp
  simp only [mul_one,hh] at h h'
  rw [h, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, h']

def AllowedFreq {n : ℕ} (a b : ZMod n) : Prop := a≠0 ∧ b≠0 ∧ a≠b ∧ a≠-b

theorem digit_lift_allowed (m g : ℕ) [NeZero m] [NeZero g] (a b : ZMod m)
    (h : AllowedFreq ((g : ZMod (m*g)) * (a.val : ZMod (m*g))) ((g : ZMod (m*g)) * (b.val : ZMod (m*g)))) : AllowedFreq a b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro ha; subst a; exact h.1 (by simp)
  · intro hb; subst b; exact h.2.1 (by simp)
  · intro hab; subst a; exact h.2.2.1 rfl
  · intro hab; rw [hab,digit_scaled_neg] at h; exact h.2.2.2 rfl

theorem digit_div_reconstruct (m g : ℕ) [NeZero m] [NeZero g] (a : ZMod (m*g))
    (ha : g ∣ a.val) : ∃ a' : ZMod m, a = (g : ZMod (m*g))*(a'.val : ZMod (m*g)) := by
  let _ : NeZero (m*g) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne g)⟩
  obtain ⟨v,hv⟩ := ha
  have hvlt : v < m := by
    have h := a.val_lt
    rw [hv] at h
    by_contra! h'
    have hh := Nat.mul_le_mul_left g h'
    rw [Nat.mul_comm m g] at h
    omega
  refine ⟨(v : ZMod m),?_⟩
  rw [ZMod.val_natCast_of_lt hvlt, ← Nat.cast_mul, ← hv, ZMod.natCast_zmod_val]

def PrimitiveFreq {n : ℕ} (a b : ZMod n) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → ¬(p ∣ a.val ∧ p ∣ b.val)

def FourierWitness {n : ℕ} [NeZero n] (a b : ZMod n) : Prop :=
  ∃ f : ZMod n → ZMod n, PanPerm f ∧ (∑ x : ZMod n, ZMod.stdAddChar (a*x+b*f x)) ≠ 0

theorem lift_primitive_freq
    (hprim : ∀ (n : ℕ) [NeZero n], 1 < n → Nat.Coprime n 6 → ∀ a b : ZMod n,
      AllowedFreq a b → PrimitiveFreq a b → FourierWitness a b)
    (n : ℕ) [NeZero n] (hn : 1 < n) (h6 : Nat.Coprime n 6) (a b : ZMod n)
    (hallowed : AllowedFreq a b) : FourierWitness a b := by
  revert a b
  revert ‹NeZero n›
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro nz a b hallowed
    let _ : NeZero n := nz
    by_cases hp : PrimitiveFreq a b
    · exact hprim n hn h6 a b hallowed hp
    · unfold PrimitiveFreq at hp
      push Not at hp
      obtain ⟨p,hprime,hpn,hpa,hpb⟩ := hp
      obtain ⟨m,hm⟩ := hpn
      have hnmp : n=m*p := hm.trans (Nat.mul_comm p m)
      have hm0 : m ≠ 0 := by intro h; simp [h] at hm; omega
      let _ : NeZero m := ⟨hm0⟩
      let _ : NeZero p := ⟨hprime.ne_zero⟩
      have hsmall : m < n := by
        rw [hm]
        have hp1 := hprime.one_lt
        calc m = 1*m := by simp
          _ < p*m := Nat.mul_lt_mul_of_pos_right hp1 (NeZero.pos m)
      clear hm
      subst n
      obtain ⟨a',ha'⟩ := digit_div_reconstruct m p a hpa
      obtain ⟨b',hb'⟩ := digit_div_reconstruct m p b hpb
      rw [ha',hb'] at hallowed
      have ha'b' := digit_lift_allowed m p a' b' hallowed
      have hm1 : 1 < m := by
        by_contra! h
        have hm' : m=1 := by omega
        subst m
        exact ha'b'.1 (Subsingleton.elim _ _)
      have h6m : Nat.Coprime m 6 := h6.coprime_dvd_left (dvd_mul_right m p)
      have h6p : Nat.Coprime p 6 := h6.coprime_dvd_left (dvd_mul_left p m)
      obtain ⟨f,hf,hfcoef⟩ := ih m hsmall hm1 h6m a' b' ha'b'
      have h2 : IsUnit (2 : ZMod p) := by
        rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
        exact (h6p.coprime_dvd_right (by decide : 2 ∣ 6)).symm
      have h3 : IsUnit (3 : ZMod p) := by
        rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
        exact (h6p.coprime_dvd_right (by decide : 3 ∣ 6)).symm
      refine ⟨digitLift m p f, digit_lift_panperm m p f hf h2 h3,?_⟩
      rw [ha',hb',digit_lift_coeff]
      exact mul_ne_zero (by exact_mod_cast hprime.ne_zero) hfcoef
