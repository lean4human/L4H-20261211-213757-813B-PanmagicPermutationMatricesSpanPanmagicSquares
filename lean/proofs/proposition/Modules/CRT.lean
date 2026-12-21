import MixedFourier
import CharacterEdge
open Matrix Finset

noncomputable def torsionEmbed (p e : ℕ) [NeZero p] : ZMod p →+ ZMod (p^(e+1)) :=
  ZMod.lift p ⟨(AddMonoidHom.mulLeft (p^e : ZMod (p^(e+1)))).comp
    (Int.castAddHom (ZMod (p^(e+1)))), by
    change (p^e : ZMod (p^(e+1))) * ((p:ℤ):ZMod (p^(e+1))) = 0
    push_cast
    rw [← pow_succ,← Nat.cast_pow,ZMod.natCast_self]⟩

theorem torsion_embed_natCast (p e : ℕ) [NeZero p] (z : ℕ) :
    torsionEmbed p e (z : ZMod p) = (p^e : ZMod (p^(e+1))) * (z : ZMod (p^(e+1))) := by
  unfold torsionEmbed
  rw [show (z : ZMod p) = ((z:ℤ):ZMod p) by push_cast; rfl, ZMod.lift_coe]
  simp

theorem torsion_embed_injective (p e : ℕ) [NeZero p] : Function.Injective (torsionEmbed p e) := by
  intro x y h
  have hx := ZMod.natCast_zmod_val x
  have hy := ZMod.natCast_zmod_val y
  rw [← hx,← hy,torsion_embed_natCast,torsion_embed_natCast] at h
  have hdiff : ((p^e * x.val : ℕ) : ZMod (p^(e+1))) = ((p^e * y.val : ℕ) : ZMod (p^(e+1))) := by
    push_cast
    exact h
  have hval := congrArg ZMod.val hdiff
  rw [ZMod.val_natCast,ZMod.val_natCast] at hval
  have hpx : p^e * x.val < p^(e+1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos (NeZero.pos p) _)
  have hpy : p^e * y.val < p^(e+1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos (NeZero.pos p) _)
  rw [Nat.mod_eq_of_lt hpx,Nat.mod_eq_of_lt hpy] at hval
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos p) _) hval)

theorem primitive_char_torsion (q e : ℕ) [Fact q.Prime] (b : ZMod (q^(e+1)))
    (hb : IsUnit b) :
    (ZMod.stdAddChar.compAddMonoidHom ((AddMonoidHom.mulLeft b).comp (torsionEmbed q e))).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro z hz
  change ZMod.stdAddChar (b*torsionEmbed q e z) = 1 at hz
  rw [← (ZMod.stdAddChar (N := q^(e+1))).map_zero_eq_one] at hz
  have h := ZMod.injective_stdAddChar hz
  apply torsion_embed_injective q e
  rw [map_zero]
  apply injective_mul_of_unit hb
  simpa using h

theorem torsion_scalar {q e : ℕ} [NeZero q] [NeZero (q^(e+1))]
    (s : ℤ) (b : ZMod (q^(e+1))) (z : ZMod q) :
    ((s : ZMod (q^(e+1))) * b) * torsionEmbed q e z =
      b * torsionEmbed q e ((s : ZMod q)*z) := by
  rw [map_int_mul_addHom]
  ring

theorem char_crt_factor {A Q : ℕ} [NeZero A] [NeZero Q] [NeZero (A*Q)]
    (E : ZMod (A*Q) ≃+* ZMod A × ZMod Q) (x : ZMod A) (y : ZMod Q) :
    ZMod.stdAddChar (E.symm (x,y)) =
      ZMod.stdAddChar (E.symm (x,0))*ZMod.stdAddChar (E.symm (0,y)) := by
  rw [← AddChar.map_add_eq_mul, ← map_add]
  congr 2
  ext <;> simp

theorem char_crt_left_injective {A Q : ℕ} [NeZero A] [NeZero Q] [NeZero (A*Q)]
    (E : ZMod (A*Q) ≃+* ZMod A × ZMod Q) :
    Function.Injective (fun x : ZMod A => ZMod.stdAddChar (E.symm (x,0))) := by
  intro x y h
  exact congrArg Prod.fst (E.symm.injective (ZMod.injective_stdAddChar h))

theorem char_crt_right_injective {A Q : ℕ} [NeZero A] [NeZero Q] [NeZero (A*Q)]
    (E : ZMod (A*Q) ≃+* ZMod A × ZMod Q) :
    Function.Injective (fun y : ZMod Q => ZMod.stdAddChar (E.symm (0,y))) := by
  intro x y h
  exact congrArg Prod.snd (E.symm.injective (ZMod.injective_stdAddChar h))

noncomputable def crtLeftChar {A Q : ℕ} [NeZero A] [NeZero Q] [NeZero (A*Q)]
    (E : ZMod (A*Q) ≃+* ZMod A × ZMod Q) : AddChar (ZMod A) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (E.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))

noncomputable def crtRightChar {A Q : ℕ} [NeZero A] [NeZero Q] [NeZero (A*Q)]
    (E : ZMod (A*Q) ≃+* ZMod A × ZMod Q) : AddChar (ZMod Q) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (E.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))

theorem crt_graph_coeff {A Q : ℕ} [NeZero A] [NeZero Q] [NeZero (A*Q)]
    (E : ZMod (A*Q) ≃+* ZMod A × ZMod Q) (a b : ZMod (A*Q))
    (f : ZMod A × ZMod Q → ZMod A × ZMod Q) :
    (∑ z : ZMod (A*Q), ZMod.stdAddChar (a*z+b*E.symm (f (E z)))) =
      mixedCoeff (crtLeftChar E) (crtRightChar E) (E a).1 (E b).1 (E a).2 (E b).2 f := by
  classical
  unfold mixedCoeff
  let g (z : ZMod A × ZMod Q) := crtLeftChar E ((E a).1*z.1+(E b).1*(f z).1) * crtRightChar E ((E a).2*z.2+(E b).2*(f z).2)
  change _ = ∑ x : ZMod A, ∑ y : ZMod Q, g (x,y)
  rw [← Fintype.sum_prod_type g]
  apply Fintype.sum_equiv E.toEquiv
  intro z
  rw [← E.symm_apply_apply (a*z+b*E.symm (f (E z)))]
  rw [map_add,map_mul,map_mul,E.apply_symm_apply]
  exact char_crt_factor E _ _

theorem small_shift_cast_inj {q : ℕ} (hq : 7 ≤ q) {s t : ℤ}
    (hs : ValidShift s) (ht : ValidShift t) (h : (s:ZMod q) = (t:ZMod q)) : s=t := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub s t q).mp h
  have he : |t-s| < (q:ℤ) := by
    rcases hs with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  by_contra hne
  have hn : t-s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have habs := Int.natAbs_dvd_natAbs.mpr hd
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) habs
  have hh' : (q:ℤ) ≤ ((t-s).natAbs : ℤ) := by exact_mod_cast hh
  rw [Int.natCast_natAbs] at hh'
  omega

theorem unit_two_shift {n : ℕ} (hn : Nat.Coprime 6 n) (t : ℤ) (ht : ValidShift t) :
    IsUnit ((2:ZMod n) + (t:ZMod n)) := by
  have h2 : Nat.Coprime 2 n := hn.coprime_dvd_left (by decide : 2 ∣ 6)
  have h3 : Nat.Coprime 3 n := hn.coprime_dvd_left (by decide : 3 ∣ 6)
  rcases ht with rfl|rfl|rfl
  · simpa using (ZMod.isUnit_iff_coprime 2 n).mpr h2
  · have h := (ZMod.isUnit_iff_coprime 3 n).mpr h3
    convert h using 1
    ring
  · norm_num

theorem unit_neg_two_shift {n : ℕ} (hn : Nat.Coprime 6 n) (t : ℤ) (ht : ValidShift t) :
    IsUnit ((-2:ZMod n) + (t:ZMod n)) := by
  have h := unit_two_shift hn (-t) (by rcases ht with rfl|rfl|rfl <;> norm_num [ValidShift])
  convert h.neg using 1
  push_cast
  ring

theorem unit_four {n : ℕ} (hn : Nat.Coprime 6 n) : IsUnit (4:ZMod n) := by
  have h := unit_two_shift hn 0 (Or.inl rfl)
  have h2 : IsUnit (2:ZMod n) := by simpa using h
  convert h2.mul h2 using 1
  ring

theorem mixed_crt_nonzero {A q e : ℕ} [NeZero A] [Fact q.Prime]
    (hA : Nat.Coprime 6 A) (hq : 7 ≤ q) (hQ : Nat.Coprime 6 (q^(e+1)))
    (E : ZMod (A*q^(e+1)) ≃+* ZMod A × ZMod (q^(e+1)))
    (a b : ZMod (A*q^(e+1))) (s : ℤ) (hs : ValidShift s)
    (hline : (E a).2 = (s : ZMod (q^(e+1))) * (E b).2)
    (hb : IsUnit (E b).2)
    (hdiff : (E a).1 ≠ (s : ZMod A) * (E b).1) :
    ∃ f : ZMod (A*q^(e+1)) → ZMod (A*q^(e+1)), PanPerm f ∧
      (∑ x, ZMod.stdAddChar (a*x+b*f x)) ≠ 0 := by
  classical
  let ι := torsionEmbed q e
  let c : ZMod A := 2
  let d : ZMod A := -2
  have hs' : (s : ZMod q) = 0 ∨ (s : ZMod q) = 1 ∨ (s : ZMod q) = -1 := by
    rcases hs with rfl|rfl|rfl <;> simp
  obtain ⟨α,β,hαβ,hchar⟩ := quadratic_character_edge q hq (s : ZMod q) hs'
  have hv (t : ℤ) (ht : ValidShift t) : (t : ZMod q) = 0 ∨ (t : ZMod q) = 1 ∨ (t : ZMod q) = -1 := by
    rcases ht with rfl|rfl|rfl <;> simp
  have hC (t : ℤ) (ht : ValidShift t) : IsUnit (c+t) := unit_two_shift hA t ht
  have hD (t : ℤ) (ht : ValidShift t) : IsUnit (d+t) := unit_neg_two_shift hA t ht
  obtain ⟨u,hu⟩ := hD s hs
  let x₁ : ZMod A := (↑u⁻¹:ZMod A)*(c+s)
  have hmatch : (c+s)*(1:ZMod A) = (d+s)*x₁ := by
    rw [← hu]
    simp [x₁,← mul_assoc]
  let f₀ := mixedPermutation ι c d (fun _ => α) (fun _ => α)
  let f₁ := mixedPermutation ι c d (changeSlope 1 α β) (changeSlope x₁ α β)
  have hB (t : ℤ) (ht : ValidShift t) : IsUnit ((2:ZMod (q^(e+1)))+(t:ZMod (q^(e+1)))) := unit_two_shift hQ t ht
  have hF (t : ℤ) (ht : ValidShift t) : (2:ZMod q)+(t:ZMod q)≠0 := by
    have hq' : Nat.Coprime 6 q := hQ.coprime_dvd_right (dvd_pow_self _ (by omega : e+1 ≠ 0))
    exact (unit_two_shift hq' t ht).ne_zero
  have f₀good : PanPerm f₀ := by
    apply (panperm_iff_shifts _).mpr
    intro t ht
    obtain ⟨k,hk,hkt⟩ : ∃ k : ℤ, ValidShift k ∧ (k : ZMod A × ZMod (q^(e+1))) = t := by
      rcases ht with rfl|rfl|rfl
      · exact ⟨0,Or.inl rfl,by simp⟩
      · exact ⟨1,Or.inr (Or.inl rfl),by simp⟩
      · exact ⟨-1,Or.inr (Or.inr rfl),by simp⟩
    rw [← hkt]
    exact mixed_permutation_shift_injective ι (torsion_embed_injective q e) c d _ _ k (hC k hk) (hD k hk)
      (hB k hk) (hF k hk) (fun x => (hαβ _ (hv k hk)).1)
      (fun x => (hαβ _ (hv k hk)).1) (fun _ _ _ => Iff.rfl)
  have f₁good : PanPerm f₁ := by
    apply (panperm_iff_shifts _).mpr
    intro t ht
    obtain ⟨k,hk,hkt⟩ : ∃ k : ℤ, ValidShift k ∧ (k : ZMod A × ZMod (q^(e+1))) = t := by
      rcases ht with rfl|rfl|rfl
      · exact ⟨0,Or.inl rfl,by simp⟩
      · exact ⟨1,Or.inr (Or.inl rfl),by simp⟩
      · exact ⟨-1,Or.inr (Or.inr rfl),by simp⟩
    rw [← hkt]
    apply mixed_permutation_shift_injective ι (torsion_embed_injective q e) c d _ _ k (hC k hk) (hD k hk)
      (hB k hk) (hF k hk)
    · intro x
      by_cases hx : x=1
      · simpa [changeSlope,hx] using (hαβ _ (hv k hk)).2
      · simpa [changeSlope,hx] using (hαβ _ (hv k hk)).1
    · intro x
      by_cases hx : x=x₁
      · simpa [changeSlope,hx] using (hαβ _ (hv k hk)).2
      · simpa [changeSlope,hx] using (hαβ _ (hv k hk)).1
    · apply changed_rows_match c d 1 x₁ α β s k (hC k hk) (hD k hk) hmatch
      intro hks
      exact (hchar _ (hv k hk)).mpr (fun h => hks (small_shift_cast_inj hq hk hs h))
  have hphase : crtLeftChar E ((E a).1*1+(E b).1*(c*1)) ≠
      crtLeftChar E ((E a).1*x₁+(E b).1*(d*x₁)) := by
    intro h
    have hh := char_crt_left_injective E h
    have hmul : ((E a).1-(s:ZMod A)*(E b).1)*(d-c) = 0 := by
      linear_combination (d+s)*hh - ((E a).1+(E b).1*d)*hmatch
    have hdc : IsUnit (d-c) := by
      have h := (unit_four hA).neg
      convert h using 1
      simp [c,d]
      ring
    have hz : (E a).1-(s:ZMod A)*(E b).1=0 := by
      apply injective_mul_of_unit hdc
      linear_combination hmul
    exact hdiff (sub_eq_zero.mp hz)
  have hc : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hψ : ( (crtRightChar E).compAddMonoidHom ((AddMonoidHom.mulLeft (E b).2).comp ι)).IsPrimitive := by
    apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
    intro z hz
    change crtRightChar E ((E b).2 * ι z) = 1 at hz
    rw [← (crtRightChar E).map_zero_eq_one] at hz
    have hh := char_crt_right_injective E hz
    apply torsion_embed_injective q e
    rw [map_zero]
    apply injective_mul_of_unit hb
    simpa using hh
  have h := mixed_coeff_nonzero ι (torsion_embed_injective q e) (crtLeftChar E) (crtRightChar E)
    (E a).1 (E b).1 (E a).2 (E b).2 c d 1 x₁ α β (s:ZMod q)
    hc (hαβ _ hs').1 (hαβ _ hs').2 (fun h => (hchar _ hs').mp h rfl)
    hphase (fun z => by rw [hline]; exact torsion_scalar s _ z) hψ
  have hlift (f : ZMod A × ZMod (q^(e+1)) → ZMod A × ZMod (q^(e+1)))
      (hf : PanPerm f) (hcoeff : mixedCoeff (crtLeftChar E) (crtRightChar E) (E a).1 (E b).1 (E a).2 (E b).2 f ≠ 0) :
      ∃ f' : ZMod (A*q^(e+1)) → ZMod (A*q^(e+1)), PanPerm f' ∧ (∑ x, ZMod.stdAddChar (a*x+b*f' x)) ≠ 0 := by
    let f' := E.symm ∘ f ∘ E
    refine ⟨f',?_,?_⟩
    · apply (panperm_iff_shifts _).mpr
      intro t ht x y hxy
      apply E.injective
      apply ((panperm_iff_shifts _).mp hf) (E t) (by rcases ht with rfl|rfl|rfl <;> simp [ValidShift])
      have hh := congrArg E hxy
      simpa [f',map_add,map_mul] using hh
    · simpa [f',Function.comp_def,crt_graph_coeff E a b f] using hcoeff
  rcases h with h|h
  · exact hlift f₁ f₁good h
  · exact hlift f₀ f₀good h

theorem crt_fiber_nonzero {A Q : ℕ} [NeZero A] [NeZero Q]
    (hA : Nat.Coprime 6 A)
    (E : ZMod (A*Q) ≃+* ZMod A × ZMod Q) (a b : ZMod (A*Q))
    (hb : (E b).2 ≠ 0)
    (τ : ZMod Q → ZMod Q) (hτ : PanPerm τ)
    (hcoeff : (∑ y : ZMod Q, crtRightChar E ((E a).2*y+(E b).2*τ y)) ≠ 0) :
    ∃ f : ZMod (A*Q) → ZMod (A*Q), PanPerm f ∧
      (∑ x, ZMod.stdAddChar (a*x+b*f x)) ≠ 0 := by
  classical
  let g (h : ZMod A → ZMod Q) (z : ZMod A × ZMod Q) := (2*z.1, τ z.2+h z.1)
  have hg (h : ZMod A → ZMod Q) : PanPerm (g h) := by
    apply (panperm_iff_shifts _).mpr
    intro t ht
    obtain ⟨s,hs,hst⟩ : ∃ s : ℤ, ValidShift s ∧ (s : ZMod A × ZMod Q) = t := by
      rcases ht with rfl|rfl|rfl
      · exact ⟨0,Or.inl rfl,by simp⟩
      · exact ⟨1,Or.inr (Or.inl rfl),by simp⟩
      · exact ⟨-1,Or.inr (Or.inr rfl),by simp⟩
    rw [← hst]
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    have hx : (2+(s : ZMod A))*x=(2+(s : ZMod A))*x' := by
      have hh := congrArg Prod.fst he
      change 2*x+(s : ZMod A)*x = 2*x'+(s : ZMod A)*x' at hh
      linear_combination hh
    have hx' := injective_mul_of_unit (unit_two_shift hA s hs) hx
    subst x'
    have hy := congrArg Prod.snd he
    change τ y + h x+(s : ZMod Q)*y = τ y'+h x+(s : ZMod Q)*y' at hy
    have hy' := (panperm_iff_shifts _).mp hτ (s:ZMod Q) (by rcases hs with rfl|rfl|rfl <;> simp [ValidShift])
    congr 1
    apply hy'
    dsimp
    linear_combination hy
  have hf (h : ZMod A → ZMod Q) :
      mixedCoeff (crtLeftChar E) (crtRightChar E) (E a).1 (E b).1 (E a).2 (E b).2 (g h) =
      (∑ x : ZMod A, crtLeftChar E ((E a).1*x+(E b).1*(2*x)) * crtRightChar E ((E b).2*h x)) *
        (∑ y : ZMod Q, crtRightChar E ((E a).2*y+(E b).2*τ y)) := by
    unfold mixedCoeff
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change crtLeftChar E _ * crtRightChar E ((E a).2*y+(E b).2*(τ y+h x)) = _
    rw [mul_add,← add_assoc]
    rw [AddChar.map_add_eq_mul (crtRightChar E)]
    ring
  let h₀ : ZMod A → ZMod Q := fun _ => 0
  let h₁ : ZMod A → ZMod Q := fun x => if x=0 then 1 else 0
  let T (h : ZMod A → ZMod Q) := ∑ x : ZMod A, crtLeftChar E ((E a).1*x+(E b).1*(2*x))*crtRightChar E ((E b).2*h x)
  have hdelta : T h₁-T h₀ = crtRightChar E (E b).2 - 1 := by
    unfold T
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single 0]
    · simp [h₀,h₁,AddChar.map_zero_eq_one]
    · intro x _ hx
      simp [h₀,h₁,hx]
    · simp
  have hne : T h₁ ≠ 0 ∨ T h₀ ≠ 0 := by
    by_contra! h
    rw [h.1,h.2,sub_self] at hdelta
    have hh : crtRightChar E (E b).2 = 1 := by linear_combination -hdelta
    rw [← (crtRightChar E).map_zero_eq_one] at hh
    exact hb (char_crt_right_injective E hh)
  obtain ⟨h,hhn⟩ : ∃ h : ZMod A → ZMod Q, T h ≠ 0 := by
    exact hne.elim (fun h => ⟨h₁,h⟩) (fun h => ⟨h₀,h⟩)
  let f := E.symm ∘ g h ∘ E
  refine ⟨f,?_,?_⟩
  · apply (panperm_iff_shifts _).mpr
    intro t ht x y hxy
    apply E.injective
    apply ((panperm_iff_shifts _).mp (hg h)) (E t) (by rcases ht with rfl|rfl|rfl <;> simp [ValidShift])
    have hh := congrArg E hxy
    simpa [f,map_add,map_mul] using hh
  · change (∑ x, ZMod.stdAddChar (a*x+b*E.symm (g h (E x)))) ≠ 0
    rw [crt_graph_coeff E a b (g h),hf]
    exact mul_ne_zero hhn hcoeff

theorem injective_char_is_shift {Q : ℕ} [NeZero Q] (ψ : AddChar (ZMod Q) ℂ)
    (hψ : Function.Injective ψ) :
    ∃ u : ZMod Q, IsUnit u ∧ ∀ x, ψ x = ZMod.stdAddChar (u*x) := by
  have hpow : ψ 1 ^ Q = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  let ζ := Complex.exp (2*Real.pi*Complex.I/Q)
  have hζ := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
  obtain ⟨k,hk,hk'⟩ := hζ.eq_pow_of_pow_eq_one hpow
  let u : ZMod Q := k
  have hEq (x : ZMod Q) : ψ x = ZMod.stdAddChar (u*x) := by
    have h₁ : ψ 1 = ZMod.stdAddChar u := by
      rw [char_eq_exp_pow,ZMod.val_natCast_of_lt hk]
      exact hk'.symm
    rw [← ZMod.natCast_zmod_val x]
    rw [← nsmul_one, AddChar.map_nsmul_eq_pow,h₁]
    rw [show u * x.val • (1:ZMod Q) = x.val • u by simp [nsmul_eq_mul,mul_comm],AddChar.map_nsmul_eq_pow]
  refine ⟨u,?_,hEq⟩
  have hu : Function.Injective (fun x : ZMod Q => u*x) := by
    intro x y h
    apply hψ
    change u*x=u*y at h
    rw [hEq,hEq,h]
  exact (IsUnit.isUnit_iff_mulLeft_bijective).mpr ⟨hu,Finite.surjective_of_injective hu⟩
