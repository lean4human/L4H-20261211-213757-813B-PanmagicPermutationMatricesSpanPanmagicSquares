import Switch
open Matrix Finset

theorem sum_supported_image {F B : Type*} [Fintype F] [Fintype B] (f : F → B)
    (hf : Function.Injective f) (g : B → ℂ)
    (hg : ∀ y, y ∉ Set.range f → g y=0) :
    ∑ y : B, g y = ∑ z : F, g (f z) := by
  classical
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (g := f) (fun _ _ _ _ h => hf h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro y _ hy
  exact hg y (fun h => hy (Finset.mem_image.mpr (by obtain ⟨z,hz⟩ := h; exact ⟨z,Finset.mem_univ _,hz⟩)))

noncomputable def mixedCoeff {A B : Type*} [CommRing A] [CommRing B] [Fintype A] [Fintype B]
    (χ : AddChar A ℂ) (ψ : AddChar B ℂ) (a b : A) (a' b' : B)
    (f : A × B → A × B) : ℂ :=
  ∑ x : A, ∑ y : B, χ (a*x+b*(f (x,y)).1) * ψ (a'*y+b'*(f (x,y)).2)

theorem mixedCoeff_difference {A B F : Type*} [CommRing A] [CommRing B] [Field F]
    [Fintype A] [Fintype B] [Fintype F] [DecidableEq F]
    (ι : F →+ B) (hι : Function.Injective ι) (χ : AddChar A ℂ) (ψ : AddChar B ℂ)
    (a b : A) (a' b' : B) (c d x₀ x₁ : A) (α β : F) :
    mixedCoeff χ ψ a b a' b' (mixedPermutation ι c d (changeSlope x₀ α β) (changeSlope x₁ α β)) -
      mixedCoeff χ ψ a b a' b' (mixedPermutation ι c d (fun _ => α) (fun _ => α)) =
      χ (a*x₀+b*(c*x₀)) *
        (∑ z : Fˣ, if IsSquare (z:F) then
          ψ (a'*ι z+b'*ι (β*z)) - ψ (a'*ι z+b'*ι (α*z)) else 0) +
      χ (a*x₁+b*(d*x₁)) *
        (∑ z : Fˣ, if IsSquare (z:F) then 0 else
          ψ (a'*ι z+b'*ι (β*z)) - ψ (a'*ι z+b'*ι (α*z))) := by
  classical
  unfold mixedCoeff
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hsum (x : A) : (∑ y : B, (
      χ (a*x + b*(mixedPermutation ι c d (changeSlope x₀ α β) (changeSlope x₁ α β) (x,y)).1) *
        ψ (a'*y+b'*(mixedPermutation ι c d (changeSlope x₀ α β) (changeSlope x₁ α β) (x,y)).2) -
      χ (a*x + b*(mixedPermutation ι c d (fun _ => α) (fun _ => α) (x,y)).1) *
        ψ (a'*y+b'*(mixedPermutation ι c d (fun _ => α) (fun _ => α) (x,y)).2))) =
      ∑ z : Fˣ, (if IsSquare (z:F) then
        χ (a*x+b*(c*x)) * (ψ (a'*ι z+b'*ι (changeSlope x₀ α β x*z)) -
          ψ (a'*ι z+b'*ι (α*z))) else
        χ (a*x+b*(d*x)) * (ψ (a'*ι z+b'*ι (changeSlope x₁ α β x*z)) -
          ψ (a'*ι z+b'*ι (α*z)))) := by
    rw [sum_supported_image (fun z : Fˣ => ι z) (fun _ _ h => Units.ext (hι h)) _ (by
      intro y hy
      have hy' : ¬∃ z : Fˣ, ι z=y := hy
      rw [mixed_apply_out ι c d _ _ x y hy',mixed_apply_out ι c d _ _ x y hy']
      ring)]
    apply Finset.sum_congr rfl
    intro z _
    rw [mixed_apply_in ι hι, mixed_apply_in ι hι]
    split_ifs <;> simp <;> ring
  simp_rw [hsum]
  rw [Finset.sum_comm]
  have hrow (z : Fˣ) :
      (∑ x : A, if IsSquare (z:F) then
        χ (a*x+b*(c*x)) * (ψ (a'*ι z+b'*ι (changeSlope x₀ α β x*z)) -
          ψ (a'*ι z+b'*ι (α*z))) else
        χ (a*x+b*(d*x)) * (ψ (a'*ι z+b'*ι (changeSlope x₁ α β x*z)) -
          ψ (a'*ι z+b'*ι (α*z)))) =
      (if IsSquare (z:F) then χ (a*x₀+b*(c*x₀)) *
        (ψ (a'*ι z+b'*ι (β*z)) - ψ (a'*ι z+b'*ι (α*z))) else 0) +
      (if IsSquare (z:F) then 0 else χ (a*x₁+b*(d*x₁)) *
        (ψ (a'*ι z+b'*ι (β*z)) - ψ (a'*ι z+b'*ι (α*z)))) := by
    by_cases hz : IsSquare (z:F)
    · simp only [hz,ite_true,add_zero]
      rw [Finset.sum_eq_single x₀]
      · rw [changeSlope_apply]
      · intro x _ hx
        rw [changeSlope_of_ne _ _ _ _ hx,sub_self,mul_zero]
      · simp
    · simp only [hz,ite_false,zero_add]
      rw [Finset.sum_eq_single x₁]
      · rw [changeSlope_apply]
      · intro x _ hx
        rw [changeSlope_of_ne _ _ _ _ hx,sub_self,mul_zero]
      · simp
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro z _ <;> split_ifs <;> simp

noncomputable def classSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (r : F) (square : Bool) : ℂ :=
  ∑ z : Fˣ, if decide (IsSquare (z:F)) = square then ψ (r*z) else 0

theorem classSum_transform {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (r : F) (hr : r ≠ 0) (square : Bool) :
    classSum ψ r square = classSum ψ 1 (if IsSquare r then square else !square) := by
  classical
  unfold classSum
  let u := Units.mk0 r hr
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro z
  have hchar := map_mul (quadraticChar F) r (z:F)
  by_cases hrs : IsSquare r <;> by_cases hzs : IsSquare (z:F)
  · have hh : IsSquare (r*(z:F)) := hrs.mul hzs
    cases square <;> simp [u,hrs,hzs,hh]
  · have hh : ¬ IsSquare (r*(z:F)) := by
      apply quadraticChar_neg_one_iff_not_isSquare.mp
      rw [hchar,(quadraticChar_one_iff_isSquare hr).mpr hrs,quadraticChar_neg_one_iff_not_isSquare.mpr hzs,mul_neg_one]
    cases square <;> simp [u,hrs,hzs,hh]
  · have hh : ¬ IsSquare (r*(z:F)) := by
      apply quadraticChar_neg_one_iff_not_isSquare.mp
      rw [hchar,quadraticChar_neg_one_iff_not_isSquare.mpr hrs,(quadraticChar_one_iff_isSquare (Units.ne_zero _)).mpr hzs,mul_one]
    cases square <;> simp [u,hrs,hzs,hh]
  · have hh : IsSquare (r*(z:F)) := by
      apply (quadraticChar_one_iff_isSquare (mul_ne_zero hr (Units.ne_zero _))).mp
      rw [hchar,quadraticChar_neg_one_iff_not_isSquare.mpr hrs,quadraticChar_neg_one_iff_not_isSquare.mpr hzs]
      norm_num
    cases square <;> simp [u,hrs,hzs,hh]

theorem classSum_diff_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    classSum ψ 1 true ≠ classSum ψ 1 false := by
  classical
  let χ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (F := F) hchar
    intro h
    have hh := congrArg (fun v : MulChar F ℂ => v (u:F)) h
    change ((quadraticChar F (u:F) : ℤ) : ℂ) = (1 : MulChar F ℂ) u at hh
    rw [hu] at hh
    norm_num at hh
  have hG := gaussSum_ne_zero_of_nontrivial (R' := ℂ)
    (by exact_mod_cast Fintype.card_ne_zero) hχ hψ
  have he : gaussSum χ ψ = classSum ψ 1 true - classSum ψ 1 false := by
    unfold gaussSum classSum
    rw [sum_supported_image (fun u : Fˣ => (u:F)) Units.val_injective _ (by
      intro z hz
      have hz0 : z=0 := by
        by_contra h
        exact hz ⟨Units.mk0 z h,rfl⟩
      subst z
      simp [χ])]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hs : IsSquare (z:F)
    · simp [χ,hs,(quadraticChar_one_iff_isSquare (Units.ne_zero z)).mpr hs]
    · simp [χ,hs,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  intro hh
  exact hG (by rw [he,hh,sub_self])

theorem mixed_coeff_nonzero {A B F : Type*} [CommRing A] [CommRing B] [Field F]
    [Fintype A] [Fintype B] [Fintype F] [DecidableEq F]
    (ι : F →+ B) (hι : Function.Injective ι) (χ : AddChar A ℂ) (ψ : AddChar B ℂ)
    (a b : A) (a' b' : B) (c d x₀ x₁ : A) (α β s : F)
    (hchar : ringChar F ≠ 2) (hα : α+s≠0) (hβ : β+s≠0)
    (hs : ¬(IsSquare (α+s) ↔ IsSquare (β+s)))
    (hphase : χ (a*x₀+b*(c*x₀)) ≠ χ (a*x₁+b*(d*x₁)))
    (hψ : ∀ z : F, a'*ι z = b'*ι (s*z))
    (hP : (ψ.compAddMonoidHom ((AddMonoidHom.mulLeft b').comp ι)).IsPrimitive) :
    mixedCoeff χ ψ a b a' b' (mixedPermutation ι c d (changeSlope x₀ α β) (changeSlope x₁ α β)) ≠ 0 ∨
      mixedCoeff χ ψ a b a' b' (mixedPermutation ι c d (fun _ => α) (fun _ => α)) ≠ 0 := by
  classical
  let P := ψ.compAddMonoidHom ((AddMonoidHom.mulLeft b').comp ι)
  have hp (z u : F) : ψ (a'*ι z+b'*ι (u*z)) = P ((u+s)*z) := by
    rw [hψ]
    change ψ (b'*ι (s*z)+b'*ι (u*z)) = ψ (b'*ι ((u+s)*z))
    congr 1
    rw [add_mul,ι.map_add,mul_add,add_comm]
  let C₀ := χ (a*x₀+b*(c*x₀))
  let C₁ := χ (a*x₁+b*(d*x₁))
  have hform :
      mixedCoeff χ ψ a b a' b' (mixedPermutation ι c d (changeSlope x₀ α β) (changeSlope x₁ α β)) -
      mixedCoeff χ ψ a b a' b' (mixedPermutation ι c d (fun _ => α) (fun _ => α)) =
      C₀ * (classSum P (β+s) true - classSum P (α+s) true) +
      C₁ * (classSum P (β+s) false - classSum P (α+s) false) := by
    rw [mixedCoeff_difference ι hι]
    simp_rw [hp]
    unfold classSum
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : IsSquare (z:F) <;> simp [hz]
    · congr 1
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : IsSquare (z:F) <;> simp [hz]
  have hG := classSum_diff_ne_zero hchar P hP
  have hnonzero : C₀ * (classSum P (β+s) true - classSum P (α+s) true) +
      C₁ * (classSum P (β+s) false - classSum P (α+s) false) ≠ 0 := by
    rw [classSum_transform P _ hβ, classSum_transform P _ hα,
      classSum_transform P _ hβ, classSum_transform P _ hα]
    by_cases hαs : IsSquare (α+s)
    · have hβs : ¬ IsSquare (β+s) := fun h => hs (iff_of_true hαs h)
      simp only [hαs,hβs,ite_true,ite_false,Bool.not_true,Bool.not_false]
      rw [show C₀ * (classSum P 1 false - classSum P 1 true) +
          C₁ * (classSum P 1 true - classSum P 1 false) =
          (C₀-C₁)*(classSum P 1 false - classSum P 1 true) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hphase) (sub_ne_zero.mpr hG.symm)
    · have hβs : IsSquare (β+s) := by by_contra h; exact hs (iff_of_false hαs h)
      simp only [hαs,hβs,ite_true,ite_false,Bool.not_true,Bool.not_false]
      rw [show C₀ * (classSum P 1 true - classSum P 1 false) +
          C₁ * (classSum P 1 false - classSum P 1 true) =
          (C₀-C₁)*(classSum P 1 true - classSum P 1 false) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hphase) (sub_ne_zero.mpr hG)
  by_contra! h
  exact hnonzero (by rw [← hform,h.1,h.2,sub_self])
