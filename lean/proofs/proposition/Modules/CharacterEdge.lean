import Mathlib

open Finset

private theorem char_shift_sum {q : ℕ} [Fact q.Prime] (hq : 7 ≤ q) (s : ZMod q) :
    ∑ x : ZMod q, quadraticChar (ZMod q) (x+s) = 0 := by
  calc
    _ = ∑ x : ZMod q, quadraticChar (ZMod q) x :=
      Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)
    _ = 0 := quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)

private theorem char_pair_sum {q : ℕ} [Fact q.Prime] (hq : 7 ≤ q) (s t : ZMod q) (hst : s ≠ t) :
    ∑ x : ZMod q, quadraticChar (ZMod q) (x+s) * quadraticChar (ZMod q) (x+t) = -1 := by
  let χ := quadraticChar (ZMod q)
  have hst' : s-t ≠ 0 := sub_ne_zero.mpr hst
  have hterm (y : ZMod q) : χ (y+(s-t)) * χ y = χ (1+(s-t)*y⁻¹) - if y=0 then 1 else 0 := by
    by_cases hy : y=0
    · simp [hy, χ]
    · rw [ite_eq_right hy, sub_zero, ← map_mul]
      have he : (y+(s-t))*y = (1+(s-t)*y⁻¹)*y^2 := by field_simp
      rw [he, map_mul, quadraticChar_sq_one' hy, mul_one]
  calc
    _ = ∑ y : ZMod q, χ (y+(s-t)) * χ y := by
      refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
      intro x; congr 2; change x+s = x+t+(s-t); ring
    _ = ∑ y : ZMod q, (χ (1+(s-t)*y⁻¹) - if y=0 then 1 else 0) := Finset.sum_congr rfl (fun y _ => hterm y)
    _ = -1 := by
      rw [Finset.sum_sub_distrib]
      have hh : ∑ y : ZMod q, χ (1+(s-t)*y⁻¹) = 0 := by
        let e : ZMod q ≃ ZMod q := (Equiv.inv _).trans ((Equiv.mulLeft₀ (s-t) hst').trans (Equiv.addLeft 1))
        calc
          _ = ∑ y : ZMod q, χ y := Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = 0 := quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
      simp [hh]

private theorem char_abs_le {q : ℕ} [Fact q.Prime] (x : ZMod q) : |quadraticChar (ZMod q) x| ≤ 1 := by
  rcases quadraticChar_isQuadratic (ZMod q) x with h | h | h <;> rw [h] <;> norm_num

private def allowed {q : ℕ} (x : ZMod q) := x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1

private theorem allowed_shift_ne {q : ℕ} (x s : ZMod q) (hx : allowed x)
    (hs : s=0 ∨ s=1 ∨ s=-1) : x+s ≠ 0 := by
  rcases hs with rfl | rfl | rfl
  · simpa using hx.1
  · intro h; exact hx.2.2 (by linear_combination h)
  · intro h; exact hx.2.1 (by linear_combination h)

private theorem pair_patterns {q : ℕ} [Fact q.Prime] (hq : 11 ≤ q) {s t : ZMod q}
    (hs : s=0 ∨ s=1 ∨ s=-1) (ht : t=0 ∨ t=1 ∨ t=-1) (hst : s ≠ t)
    (v w : ℤ) (hv : v=1 ∨ v=-1) (hw : w=1 ∨ w=-1) :
    ∃ x : ZMod q, allowed x ∧ quadraticChar (ZMod q) (x+s) = v ∧ quadraticChar (ZMod q) (x+t) = w := by
  classical
  let χ := quadraticChar (ZMod q)
  let f : ZMod q → ℤ := fun x => (1+v*χ (x+s))*(1+w*χ (x+t))
  have hsum : ∑ x : ZMod q, f x = (q : ℤ)-v*w := by
    calc
      _ = ∑ x : ZMod q, (1 + w * quadraticChar (ZMod q) (x+t) + v * quadraticChar (ZMod q) (x+s) + (v*w)*(quadraticChar (ZMod q) (x+s)*quadraticChar (ZMod q) (x+t))) := by
        apply Finset.sum_congr rfl; intro x _; dsimp [f,χ]; ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [char_shift_sum (by omega) t, char_shift_sum (by omega) s, char_pair_sum (by omega) s t hst]
        simp [ZMod.card]
        ring
  by_contra! hn
  have hz (x : ZMod q) (hx : allowed x) : f x = 0 := by
    have h1 := quadraticChar_dichotomy (allowed_shift_ne x s hx hs)
    have h2 := quadraticChar_dichotomy (allowed_shift_ne x t hx ht)
    have hh := hn x hx
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp_all [f,χ]
  have hbound (x : ZMod q) : f x ≤ 4 := by
    have h1 := abs_le.mp (char_abs_le (x+s))
    have h2 := abs_le.mp (char_abs_le (x+t))
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> dsimp [f,χ] <;> nlinarith
  have hsmall (x : ZMod q) (hxs : x = -s ∨ x = -t) : f x ≤ 2 := by
    rcases hxs with rfl | rfl
    · have h := abs_le.mp (char_abs_le (-s+t))
      simp only [f,neg_add_cancel,quadraticChar_zero,mul_zero,add_zero,one_mul,χ]
      rcases hw with rfl | rfl <;> linarith
    · have h := abs_le.mp (char_abs_le (-t+s))
      simp only [f,neg_add_cancel,quadraticChar_zero,mul_zero,add_zero,mul_one,χ]
      rcases hv with rfl | rfl <;> linarith
  let g : ZMod q → ℤ := fun x => if x = -s ∨ x = -t then 2 else if allowed x then 0 else 4
  have hfg : ∑ x : ZMod q, f x ≤ ∑ x : ZMod q, g x := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hxs : x = -s ∨ x = -t
    · simpa [g,hxs] using hsmall x hxs
    · by_cases hx : allowed x
      · simp [g,hxs,hx,hz x hx]
      · simpa [g,hxs,hx] using hbound x
  have hg : ∑ x : ZMod q, g x ≤ 8 := by
    have h0 : (1 : ZMod q) ≠ -1 := by
      intro h; have h' : (2 : ZMod q) = 0 := by linear_combination h
      have hv' := congrArg ZMod.val h'
      rw [ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hv'
      omega
    let T : Finset (ZMod q) := {0,1,-1}
    have hT : ∑ x : ZMod q, g x = ∑ x ∈ T, g x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hx' : allowed x := by simpa [T,allowed] using hx
      have hs' : x ≠ -s := by intro h; exact allowed_shift_ne x s hx' hs (by rw [h]; simp)
      have ht' : x ≠ -t := by intro h; exact allowed_shift_ne x t hx' ht (by rw [h]; simp)
      simp [g,hs',ht',hx']
    rw [hT]
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      simp_all [T,g,allowed,Finset.sum_insert,Ne.symm h0]
  rw [hsum] at hfg
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> norm_num at hfg <;> omega

private theorem boolean_cube_edge (P : Bool → Bool → Bool → Prop) (h :
    (∀ x y, ∃ z, P x y z) ∧ (∀ x z, ∃ y, P x y z) ∧ (∀ y z, ∃ x, P x y z))
    (hn : ¬ ∃ x y, P x y false ∧ P x y true) :
    ∃ b : Bool, ∀ x y z, P x y z → (x ^^ y ^^ z) = b := by
  classical
  obtain ⟨b,hb⟩ := h.1 false false
  refine ⟨b, ?_⟩
  cases b <;> have h1 := h.2.1 false true <;> have h2 := h.2.2 false true <;>
    have h3 := h.2.1 true false <;> have h4 := h.2.2 true false <;>
    have h5 := h.2.1 false false <;> have h6 := h.2.2 false false <;>
    have h7 := h.2.1 true true <;> have h8 := h.2.2 true true <;>
    push Not at hn <;>
    have hn00 := hn false false <;> have hn01 := hn false true <;>
    have hn10 := hn true false <;> have hn11 := hn true true <;>
    simp only [Bool.exists_bool] at h1 h2 h3 h4 h5 h6 h7 h8 <;>
    intro x y z hz <;> cases x <;> cases y <;> cases z <;> simp_all

private theorem char_power_sum {q : ℕ} [Fact q.Prime] (i : ℕ) (hi : i ≠ 0) :
    ∑ x : ZMod q, x^i = if q-1 ∣ i then -1 else 0 := by
  classical
  let e : (ZMod q)ˣ ↪ ZMod q := ⟨fun x => x, Units.val_injective⟩
  have he : univ.map e = univ \ ({0} : Finset (ZMod q)) := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, e] using! isUnit_iff_ne_zero
  calc
    _ = ∑ x ∈ univ \ ({0} : Finset (ZMod q)), x^i := by
      rw [← sum_sdiff ({0} : Finset (ZMod q)).subset_univ, sum_singleton, zero_pow hi, add_zero]
    _ = ∑ x : (ZMod q)ˣ, (x^i : ZMod q) := by simp [e, ← he, univ.sum_map e]
    _ = _ := by rw [FiniteField.sum_pow_units, ZMod.card]

private theorem cubic_moment {q : ℕ} [Fact q.Prime] {m r : ℕ} (hq : q=2*m+1)
    (hm : 6 ≤ m) (hr : r=2 ∨ r=4) (heven : Even m) :
    ∑ x : ZMod q, x^(2*m-r) * (x^3-x)^m =
      -((-1 : ZMod q)^(m-(m+r)/2) * (Nat.choose m ((m+r)/2) : ZMod q)) := by
  have hpow (x : ZMod q) : x^3-x = x*(x^2+(-1)) := by ring
  simp_rw [hpow,mul_pow,add_pow]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum (j : ℕ) (hj : j ∈ Finset.range (m+1)) :
      ∑ x : ZMod q, x^(2*m-r) * (x^m * ((x^2)^j * (-1)^(m-j) * (m.choose j : ZMod q))) =
        ((-1 : ZMod q)^(m-j) * (m.choose j : ZMod q)) *
           (if j=(m+r)/2 then -1 else 0) := by
    have hj' := Finset.mem_range.mp hj
    have hne : (1:ZMod q) ≠ -1 := by
      intro h
      have hh : (2:ZMod q)=0 := by linear_combination h
      have hh' := congrArg ZMod.val hh
      rw [ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hh'
      omega
    have hterm (x : ZMod q) : x^(2*m-r) * (x^m * ((x^2)^j * (-1)^(m-j) * (m.choose j : ZMod q))) =
        ((-1 : ZMod q)^(m-j) * (m.choose j : ZMod q)) * x^((2*m-r)+m+2*j) := by
      rw [← pow_mul, pow_add,pow_add]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [char_power_sum _ (by omega)]
    have hd : q-1 ∣ (2*m-r)+m+2*j ↔ j=(m+r)/2 := by
      rw [hq]
      constructor
      · rintro ⟨k,hk⟩
        rw [show 2*m+1-1=2*m by omega] at hk
        have hk4 : k = 2 := by
          have hl : 2*m < (2*m-r)+m+2*j := by omega
          have hu : (2*m-r)+m+2*j < 6*m := by omega
          have hkl : 2 ≤ k := by
            by_contra! h; have h' := Nat.mul_le_mul_left (2*m) (show k ≤ 1 by omega); omega
          have hku : k < 3 := by
            by_contra! h; have h' := Nat.mul_le_mul_left (2*m) h; omega
          omega
        rw [hk4] at hk
        omega
      · intro h; refine ⟨2,?_⟩; rcases heven with ⟨u,hu⟩; omega
    simp only [hd]
  rw [Finset.sum_congr rfl hsum]
  simp_rw [mul_ite,mul_neg,mul_one,mul_zero]
  rw [Finset.sum_ite_eq' _ _ _]
  simp [Finset.mem_range.mpr (show (m+r)/2 < m+1 by omega)]

private theorem cubic_constant_impossible {q : ℕ} [Fact q.Prime] (hq : 11 ≤ q) (k : ℤ)
    (hk : k=1 ∨ k=-1) (hc : ∀ x : ZMod q, allowed x → quadraticChar (ZMod q) (x^3-x)=k) : False := by
  have hprime : q.Prime := Fact.out
  have hodd : Odd q := hprime.odd_of_ne_two (by omega)
  obtain ⟨m,hm⟩ := hodd
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hp (x : ZMod q) (hx : allowed x) : (x^3-x)^m = (k : ZMod q) := by
    have h := quadraticChar_eq_pow_of_char_ne_two' hchar (x^3-x)
    rw [hc x hx, ZMod.card, show q/2=m by omega] at h
    exact h.symm
  have hk0 : (k : ZMod q) ≠ 0 := by rcases hk with rfl | rfl <;> simp
  obtain ⟨u,hu,_,_⟩ := pair_patterns hq (s:=0) (t:=1) (by simp) (by simp) zero_ne_one (1:ℤ) 1 (by simp) (by simp)
  have hnu : allowed (-u) := by
    refine ⟨neg_ne_zero.mpr hu.1, ?_, ?_⟩
    · intro h; exact hu.2.2 (by linear_combination -h)
    · intro h; exact hu.2.1 (by linear_combination -h)
  have hneg : (-u)^3-(-u)=-(u^3-u) := by ring
  have h1 := hp u hu
  have h2 := hp (-u) hnu
  rw [hneg, neg_pow, h1] at h2
  have hmEven : Even m := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    rw [ho.neg_one_pow, neg_one_mul] at h2
    have h3 : (2:ZMod q) * (k : ZMod q)=0 := by linear_combination -h2
    have h4 : (2:ZMod q)=0 := (mul_eq_zero.mp h3).resolve_right hk0
    have h5 := congrArg ZMod.val h4
    rw [ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at h5
    omega
  have hm6 : 6 ≤ m := by rcases hmEven with ⟨v,hv⟩; omega
  have hmoment (r : ℕ) (hr : r=2 ∨ r=4) :
      ∑ x : ZMod q, x^(2*m-r)*(x^3-x)^m = -2*(k : ZMod q) := by
    have hne : (1:ZMod q) ≠ -1 := by
      intro h
      have hh : (2:ZMod q)=0 := by linear_combination h
      have hh' := congrArg ZMod.val hh
      rw [ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hh'
      omega
    have hterm (x : ZMod q) : x^(2*m-r)*(x^3-x)^m = (k : ZMod q)*x^(2*m-r) -
        (if x=1 then (k : ZMod q) else 0) - (if x= -1 then (k : ZMod q) else 0) := by
      by_cases ha : allowed x
      · rw [hp x ha, ite_eq_right ha.2.1, ite_eq_right ha.2.2]; ring
      · have hcases : x=0 ∨ x=1 ∨ x= -1 := by unfold allowed at ha; push Not at ha; tauto
        rcases hcases with rfl | rfl | rfl
        · simp [zero_pow (show 2*m-r≠0 by omega)]
        · simp [hne, zero_pow (show m≠0 by omega)]
        · have he : Even (2*m-r) := by
            rcases hr with rfl | rfl
            · exact ⟨m-1,by omega⟩
            · exact ⟨m-2,by omega⟩
          have hzero : (-1:ZMod q)^3 - (-1)=0 := by ring
          rw [hzero, zero_pow (show m≠0 by omega)]
          simp [Ne.symm hne, he.neg_one_pow]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [FiniteField.sum_pow_lt_card_sub_one (ZMod q) _ (by rw [ZMod.card]; omega)]
    simp
    ring
  have h2m := cubic_moment hm hm6 (r:=2) (by simp) hmEven
  have h4m := cubic_moment hm hm6 (r:=4) (by simp) hmEven
  rw [hmoment 2 (by simp)] at h2m
  rw [hmoment 4 (by simp)] at h4m
  have hEq := h2m.symm.trans h4m
  have hj : (m+4)/2 = (m+2)/2+1 := by omega
  rw [hj] at hEq
  let j := (m+2)/2
  have hjm : j+1 ≤ m := by dsimp [j]; omega
  have hpow : m-j=(m-(j+1))+1 := by omega
  change -((-1 : ZMod q)^(m-j) * (m.choose j : ZMod q)) = -((-1 : ZMod q)^(m-(j+1)) * (m.choose (j+1) : ZMod q)) at hEq
  rw [hpow,pow_succ] at hEq
  have hC : (m.choose (j+1) : ZMod q) = -(m.choose j : ZMod q) := by
    apply (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) : (-1 : ZMod q)^(m-(j+1)) ≠ 0))
    linear_combination hEq
  have hrec := congrArg (fun z : ℕ => (z : ZMod q)) (Nat.choose_succ_right_eq m j)
  push_cast at hrec
  rw [hC, Nat.cast_sub (by omega : j ≤ m)] at hrec
  have hzero : (m.choose j : ZMod q) * (m+1 : ℕ) = 0 := by push_cast; linear_combination -hrec
  have hm1 : ((m+1 : ℕ) : ZMod q) ≠ 0 := by
    intro h; have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hh
    omega
  have hchoose : (m.choose j : ZMod q)=0 := (mul_eq_zero.mp hzero).resolve_right hm1
  rw [hchoose,mul_zero,neg_zero] at h2m
  have h4 : (2 : ZMod q) * (k : ZMod q)=0 := by linear_combination -h2m
  have h5 : (2 : ZMod q)=0 := (mul_eq_zero.mp h4).resolve_right hk0
  have h6 := congrArg ZMod.val h5
  rw [ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at h6
  omega

private theorem edge_at {q : ℕ} [Fact q.Prime] (hq : 11 ≤ q) (s t u : ZMod q)
    (hs : s=0 ∨ s=1 ∨ s=-1) (ht : t=0 ∨ t=1 ∨ t=-1) (hu : u=0 ∨ u=1 ∨ u=-1)
    (hst : s≠t) (hsu : s≠u) (htu : t≠u) :
    ∃ α β : ZMod q, allowed α ∧ allowed β ∧
      quadraticChar (ZMod q) (α+t)=quadraticChar (ZMod q) (β+t) ∧
      quadraticChar (ZMod q) (α+u)=quadraticChar (ZMod q) (β+u) ∧
      quadraticChar (ZMod q) (α+s)≠quadraticChar (ZMod q) (β+s) := by
  classical
  let sign : Bool → ℤ := fun b => if b then -1 else 1
  let P : Bool → Bool → Bool → Prop := fun a b c => ∃ x : ZMod q, allowed x ∧
    quadraticChar (ZMod q) (x+t)=sign a ∧ quadraticChar (ZMod q) (x+u)=sign b ∧ quadraticChar (ZMod q) (x+s)=sign c
  have hsign (x z : ZMod q) (hx : allowed x) (hz : z=0 ∨ z=1 ∨ z=-1) : ∃ b, quadraticChar (ZMod q) (x+z)=sign b := by
    rcases quadraticChar_dichotomy (allowed_shift_ne x z hx hz) with hh | hh
    · exact ⟨false,hh⟩
    · exact ⟨true,hh⟩
  have hsign' (b : Bool) : sign b=1 ∨ sign b=-1 := by cases b <;> simp [sign]
  have hP : (∀ a b, ∃ c, P a b c) ∧ (∀ a c, ∃ b, P a b c) ∧ (∀ b c, ∃ a, P a b c) := by
    refine ⟨?_,?_,?_⟩
    · intro a b
      obtain ⟨x,hx,ha,hb⟩ := pair_patterns hq ht hu htu (sign a) (sign b) (hsign' a) (hsign' b)
      obtain ⟨c,hc⟩ := hsign x s hx hs
      exact ⟨c,x,hx,ha,hb,hc⟩
    · intro a c
      obtain ⟨x,hx,ha,hc⟩ := pair_patterns hq ht hs hst.symm (sign a) (sign c) (hsign' a) (hsign' c)
      obtain ⟨b,hb⟩ := hsign x u hx hu
      exact ⟨b,x,hx,ha,hb,hc⟩
    · intro b c
      obtain ⟨x,hx,hb,hc⟩ := pair_patterns hq hu hs hsu.symm (sign b) (sign c) (hsign' b) (hsign' c)
      obtain ⟨a,ha⟩ := hsign x t hx ht
      exact ⟨a,x,hx,ha,hb,hc⟩
  by_contra hn
  have hn' : ¬ ∃ a b, P a b false ∧ P a b true := by
    rintro ⟨a,b,⟨α,hα,hαt,hαu,hαs⟩,⟨β,hβ,hβt,hβu,hβs⟩⟩
    apply hn
    refine ⟨α,β,hα,hβ,hαt.trans hβt.symm,hαu.trans hβu.symm,?_⟩
    rw [hαs,hβs]; decide
  obtain ⟨c,hc⟩ := boolean_cube_edge P hP hn'
  refine cubic_constant_impossible hq (sign c) (hsign' c) ?_
  intro x hx
  obtain ⟨a,ha⟩ := hsign x t hx ht
  obtain ⟨b,hb⟩ := hsign x u hx hu
  obtain ⟨d,hd⟩ := hsign x s hx hs
  have hpar := hc a b d ⟨x,hx,ha,hb,hd⟩
  have hprod : (x+t)*(x+u)*(x+s)=x^3-x := by
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
      first | contradiction | ring
  rw [← hprod,map_mul,map_mul,ha,hb,hd,← hpar]
  cases a <;> cases b <;> cases d <;> decide

private theorem edge_seven : ∀ s : ZMod 7, s=0 ∨ s=1 ∨ s=-1 → ∃ α β : ZMod 7,
  (∀ t, (t=0 ∨ t=1 ∨ t=-1) → α+t≠0 ∧ β+t≠0) ∧
  (∀ t, (t=0 ∨ t=1 ∨ t=-1) → ((IsSquare (α+t) ↔ IsSquare (β+t)) ↔ t≠s)) := by
  simp only [isSquare_iff_exists_sq,pow_two]
  let _ : Fintype (ZMod 7) := ZMod.fintype 7
  decide

theorem quadratic_character_edge (q : ℕ) [Fact q.Prime] (hq : 7 ≤ q) (s : ZMod q)
    (hs : s=0 ∨ s=1 ∨ s=-1) : ∃ α β : ZMod q,
      (∀ t, (t=0 ∨ t=1 ∨ t=-1) → α+t≠0 ∧ β+t≠0) ∧
      (∀ t, (t=0 ∨ t=1 ∨ t=-1) → ((IsSquare (α+t) ↔ IsSquare (β+t)) ↔ t≠s)) := by
  have hp : q.Prime := Fact.out
  by_cases hq7 : q=7
  · subst q
    exact edge_seven s hs
  have hq11 : 11 ≤ q := by
    by_contra! h
    interval_cases q <;> first | exact hq7 rfl | norm_num at hp
  have hne : (1:ZMod q) ≠ -1 := by
    intro h
    have hh : (2:ZMod q)=0 := by linear_combination h
    have hh' := congrArg ZMod.val hh
    rw [ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hh'
    omega
  have he (t u : ZMod q) (ht : t=0 ∨ t=1 ∨ t=-1) (hu : u=0 ∨ u=1 ∨ u=-1)
      (hst : s≠t) (hsu : s≠u) (htu : t≠u)
      (hcover : ∀ z : ZMod q, (z=0 ∨ z=1 ∨ z=-1) → z=s ∨ z=t ∨ z=u) :
      ∃ α β : ZMod q,
        (∀ z, (z=0 ∨ z=1 ∨ z=-1) → α+z≠0 ∧ β+z≠0) ∧
        (∀ z, (z=0 ∨ z=1 ∨ z=-1) → ((IsSquare (α+z) ↔ IsSquare (β+z)) ↔ z≠s)) := by
    obtain ⟨α,β,hα,hβ,ht',hu',hs'⟩ := edge_at hq11 s t u hs ht hu hst hsu htu
    refine ⟨α,β,fun z hz => ⟨allowed_shift_ne α z hα hz,allowed_shift_ne β z hβ hz⟩,?_⟩
    intro z hz
    rw [← quadraticChar_one_iff_isSquare (allowed_shift_ne α z hα hz),
      ← quadraticChar_one_iff_isSquare (allowed_shift_ne β z hβ hz)]
    rcases hcover z hz with rfl | rfl | rfl
    · have hαs := quadraticChar_dichotomy (allowed_shift_ne α z hα hs)
      have hβs := quadraticChar_dichotomy (allowed_shift_ne β z hβ hs)
      rcases hαs with h1|h1 <;> rcases hβs with h2|h2 <;> simp_all
    · rw [ht']; simp [hst.symm]
    · rw [hu']; simp [hsu.symm]
  rcases hs with rfl | rfl | rfl
  · exact he 1 (-1) (by simp) (by simp) zero_ne_one (by simp) hne (by tauto)
  · exact he 0 (-1) (by simp) (by simp) one_ne_zero hne (by simp) (by tauto)
  · exact he 0 1 (by simp) (by simp) (by simp) (Ne.symm hne) zero_ne_one (by tauto)
