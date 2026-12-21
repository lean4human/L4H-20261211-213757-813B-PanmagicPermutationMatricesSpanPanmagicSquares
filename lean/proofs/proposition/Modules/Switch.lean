import Composite
open Matrix Finset

def PanPerm {R : Type*} [Add R] [Sub R] (f : R → R) : Prop :=
  Function.Injective f ∧ Function.Injective (fun x => x+f x) ∧ Function.Injective (fun x => x-f x)

def ValidShift {R : Type*} [Zero R] [One R] [Neg R] (t : R) : Prop :=
  t=0 ∨ t=1 ∨ t=-1

theorem panperm_iff_shifts {R : Type*} [CommRing R] (f : R → R) :
    PanPerm f ↔ ∀ t : R, ValidShift t → Function.Injective (fun x => f x+t*x) := by
  constructor
  · rintro ⟨h₀,h₁,h₂⟩ t (rfl|rfl|rfl)
    · simpa using h₀
    · simpa [add_comm] using h₁
    · intro x y h
      apply h₂
      linear_combination -h
  · intro h
    refine ⟨?_,?_,?_⟩
    · simpa using h 0 (Or.inl rfl)
    · simpa [add_comm] using h 1 (Or.inr (Or.inl rfl))
    · intro x y hxy
      apply h (-1) (Or.inr (Or.inr rfl))
      simp
      linear_combination -hxy

theorem panperm_graph_generator {n : ℕ} [NeZero n] (f : ZMod n → ZMod n) (hf : PanPerm f) :
    ∃ M ∈ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ)),
      ∀ a b : ZMod n, matrixCoeff (complexMatrix M) a b =
        ∑ i, ZMod.stdAddChar (a*i+b*f i) := by
  classical
  let e := ZMod.finEquiv n
  let σ := e.symm ∘ f ∘ e
  have he : certToZMod σ = f := by ext i; simp [certToZMod,σ,e]
  have hσ : permCert σ := by
    obtain ⟨h₀,h₁,h₂⟩ := hf
    refine ⟨e.symm.injective.comp (h₀.comp e.injective),?_,?_⟩
    · intro i j hij
      have h := congrArg e hij
      simp [σ,e] at h
      exact e.injective (h₁ h)
    · intro i j hij
      have h := congrArg e hij
      simp [σ,e] at h
      exact e.injective (h₂ h)
  exact ⟨certMatrix σ,cert_matrix_generator σ hσ,fun a b => by rw [cert_matrix_coeff,he]⟩

theorem injective_mul_of_unit {R : Type*} [CommRing R] {a : R} (ha : IsUnit a) :
    Function.Injective (fun x : R => a*x) := by
  obtain ⟨u,rfl⟩ := ha
  intro x y h
  have he := congrArg (fun z : R => (↑u⁻¹ : R) * z) h
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using he

theorem square_mul_ne_class {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a b z z' : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) (_hz' : z' ≠ 0)
    (he : IsSquare a ↔ IsSquare b) (hs : IsSquare z) (hs' : ¬ IsSquare z') :
    a*z ≠ b*z' := by
  intro h
  have hc := congrArg (quadraticChar F) h
  rw [map_mul,map_mul,(quadraticChar_one_iff_isSquare hz).mpr hs,
    quadraticChar_neg_one_iff_not_isSquare.mpr hs'] at hc
  have hab : quadraticChar F a = quadraticChar F b := by
    rcases quadraticChar_dichotomy ha with hh|hh
    · rw [hh,(quadraticChar_one_iff_isSquare hb).mpr (he.mp ((quadraticChar_one_iff_isSquare ha).mp hh))]
    · rw [hh,quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => (quadraticChar_neg_one_iff_not_isSquare.mp hh) (he.mpr h))]
  rw [hab,mul_one,mul_neg_one] at hc
  have hbb : quadraticChar F b ≠ 0 := fun h => hb (quadraticChar_eq_zero_iff.mp h)
  omega

theorem mixedRows_injective {A F : Type*} [CommRing A] [Field F] [Fintype F] [DecidableEq F]
    (C D : A) (hC : IsUnit C) (hD : IsUnit D)
    (α β : A → F) (hα : ∀ x, α x ≠ 0) (hβ : ∀ x, β x ≠ 0)
    (hmatch : ∀ x x', C*x = D*x' → (IsSquare (α x) ↔ IsSquare (β x'))) :
    Function.Injective (fun z : A × Fˣ =>
      if IsSquare (z.2 : F) then (C*z.1,α z.1*z.2) else (D*z.1,β z.1*z.2)) := by
  classical
  rintro ⟨x,z⟩ ⟨x',z'⟩ h
  by_cases hz : IsSquare (z : F)
  · by_cases hz' : IsSquare (z' : F)
    · simp only [hz,hz',ite_true,Prod.mk.injEq] at h
      have hx : x=x' := injective_mul_of_unit hC h.1
      subst x'
      congr 1
      apply Units.ext
      exact mul_left_cancel₀ (hα x) h.2
    · simp only [hz,hz',ite_true,ite_false,Prod.mk.injEq] at h
      exact False.elim (square_mul_ne_class (hα _) (hβ _) (Units.ne_zero _) (Units.ne_zero _)
        (hmatch _ _ h.1) hz hz' h.2)
  · by_cases hz' : IsSquare (z' : F)
    · simp only [hz,hz',ite_true,ite_false,Prod.mk.injEq] at h
      exact False.elim (square_mul_ne_class (hα _) (hβ _) (Units.ne_zero _) (Units.ne_zero _)
        (hmatch _ _ h.1.symm) hz' hz h.2.symm)
    · simp only [hz,hz',ite_false,Prod.mk.injEq] at h
      have hx : x=x' := injective_mul_of_unit hD h.1
      subst x'
      congr 1
      apply Units.ext
      exact mul_left_cancel₀ (hβ x) h.2

noncomputable def mixedPermutation {A B F : Type*} [CommRing A] [CommRing B] [Field F] [Fintype F]
    (ι : F →+ B) (c d : A) (α β : A → F) (xy : A × B) : A × B := by
  classical
  exact if h : ∃ z : Fˣ, ι z = xy.2 then
    let z := Classical.choose h
    if IsSquare (z : F) then (c*xy.1,ι (α xy.1*z)) else (d*xy.1,ι (β xy.1*z))
  else (c*xy.1,2*xy.2)

theorem mixed_apply_in {A B F : Type*} [CommRing A] [CommRing B] [Field F] [Fintype F]
    (ι : F →+ B) (hι : Function.Injective ι) (c d : A) (α β : A → F)
    (x : A) (z : Fˣ) :
    mixedPermutation ι c d α β (x,ι z) =
      by classical exact if IsSquare (z:F) then (c*x,ι (α x*z)) else (d*x,ι (β x*z)) := by
  classical
  let h : ∃ w : Fˣ, ι w = ι z := ⟨z,rfl⟩
  have hz : Classical.choose h = z := Units.ext (hι (Classical.choose_spec h))
  simp only [mixedPermutation, dite_eq_left h, hz]

theorem mixed_apply_out {A B F : Type*} [CommRing A] [CommRing B] [Field F] [Fintype F]
    (ι : F →+ B) (c d : A) (α β : A → F) (x : A) (y : B)
    (hy : ¬ ∃ z : Fˣ, ι z = y) :
    mixedPermutation ι c d α β (x,y) = (c*x,2*y) := by
  classical
  simp only [mixedPermutation,dite_eq_right hy]

theorem mixed_in_shift {A B F : Type*} [CommRing A] [CommRing B] [Field F] [Fintype F]
    (ι : F →+ B) (hι : Function.Injective ι) (c d : A) (α β : A → F)
    (t : ℤ) (x : A) (z : Fˣ) :
    mixedPermutation ι c d α β (x,ι z) + (t : A × B)*(x,ι z) =
      by classical exact if IsSquare (z:F) then ((c+t)*x,ι ((α x+t)*z)) else ((d+t)*x,ι ((β x+t)*z)) := by
  classical
  rw [mixed_apply_in ι hι]
  split_ifs
  all_goals
    ext
    · change _ + (t : A)*x = _
      ring
    · change ι (_ * (z:F)) + (t:B)*ι (z:F) = ι ((_ + (t:F))*(z:F))
      rw [add_mul,map_add]
      congr 1
      simp only [← zsmul_eq_mul,map_zsmul]

theorem map_int_mul_addHom {F B : Type*} [Ring F] [Ring B]
    (ι : F →+ B) (t : ℤ) (z : F) :
    ι ((t:F)*z) = (t:B)*ι z := by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem mixed_out_shift {A B F : Type*} [CommRing A] [CommRing B] [Field F] [Fintype F]
    (ι : F →+ B) (c d : A) (α β : A → F) (t : ℤ) (x : A) (y : B)
    (hy : ¬ ∃ z : Fˣ, ι z = y) :
    mixedPermutation ι c d α β (x,y) + (t : A × B)*(x,y) =
      ((c+t)*x,(2+t)*y) := by
  rw [mixed_apply_out ι c d α β x y hy]
  ext <;> simp <;> ring

theorem torsion_nonzero_image_mul {F B : Type*} [Field F] [CommRing B]
    (ι : F →+ B) (t : ℤ) (hF : (t:F) ≠ 0) (hB : IsUnit (t:B)) (y : B) :
    (∃ z : Fˣ, ι z = (t:B)*y) ↔ ∃ z : Fˣ, ι z = y := by
  constructor
  · rintro ⟨z,hz⟩
    let w := Units.mk0 ((t:F)⁻¹ * (z:F)) (mul_ne_zero (inv_ne_zero hF) (Units.ne_zero _))
    refine ⟨w,injective_mul_of_unit hB ?_⟩
    change (t:B)*ι (w:F) = (t:B)*y
    rw [← map_int_mul_addHom,← hz]
    congr 1
    change (t:F)*((t:F)⁻¹*(z:F)) = z
    rw [← mul_assoc,mul_inv_cancel₀ hF,one_mul]
  · rintro ⟨z,rfl⟩
    exact ⟨Units.mk0 ((t:F)*(z:F)) (mul_ne_zero hF (Units.ne_zero _)),map_int_mul_addHom ι t z⟩

theorem mixed_permutation_shift_injective {A B F : Type*} [CommRing A] [CommRing B] [Field F]
    [Fintype F] [DecidableEq F] (ι : F →+ B) (hι : Function.Injective ι)
    (c d : A) (α β : A → F) (t : ℤ)
    (hC : IsUnit (c+t)) (hD : IsUnit (d+t)) (hB : IsUnit (2+(t:B))) (hF : 2+(t:F)≠0)
    (hα : ∀ x, α x+t≠0) (hβ : ∀ x, β x+t≠0)
    (hmatch : ∀ x x', (c+t)*x=(d+t)*x' →
      (IsSquare (α x+t) ↔ IsSquare (β x'+t))) :
    Function.Injective (fun xy : A × B => mixedPermutation ι c d α β xy + (t:A×B)*xy) := by
  classical
  let f (xy : A × Fˣ) := if IsSquare (xy.2 : F)
    then ((c+t)*xy.1,(α xy.1+t)*xy.2) else ((d+t)*xy.1,(β xy.1+t)*xy.2)
  have hf : Function.Injective f := mixedRows_injective _ _ hC hD _ _ hα hβ hmatch
  have hin (x : A) (z : Fˣ) :
      mixedPermutation ι c d α β (x,ι z) + (t:A×B)*(x,ι z) =
        ((f (x,z)).1,ι ((f (x,z)).2)) := by
    rw [mixed_in_shift ι hι]
    by_cases hs : IsSquare (z:F) <;> simp [f,hs]
  have hnonzero (x : A) (z : Fˣ) : (f (x,z)).2 ≠ 0 := by
    by_cases hs : IsSquare (z:F)
    · simp only [f,hs,ite_true]
      exact mul_ne_zero (hα x) (Units.ne_zero _)
    · simp only [f,hs,ite_false]
      exact mul_ne_zero (hβ x) (Units.ne_zero _)
  have hout (y : B) (hy : ¬ ∃ z : Fˣ, ι z=y) :
      ¬ ∃ z : Fˣ, ι z=(2+(t:B))*y := by
    have h' := torsion_nonzero_image_mul ι (2+t) (by simpa using hF) (by simpa using hB) y
    simpa using (fun h => hy (h'.mp h))
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  dsimp only at h
  by_cases hy : ∃ z : Fˣ, ι z=y
  · obtain ⟨z,rfl⟩ := hy
    rw [hin] at h
    by_cases hy' : ∃ z' : Fˣ, ι z'=y'
    · obtain ⟨z',rfl⟩ := hy'
      rw [hin] at h
      have hh : f (x,z) = f (x',z') := Prod.ext (congrArg (fun v : A × B => v.1) h) (hι (congrArg (fun v : A × B => v.2) h))
      have he := hf hh
      exact congrArg (fun v : A × Fˣ => (v.1,ι v.2)) he
    · rw [mixed_out_shift ι c d α β t x' y' hy'] at h
      exact False.elim (hout y' hy' ⟨Units.mk0 _ (hnonzero x z),congrArg Prod.snd h⟩)
  · rw [mixed_out_shift ι c d α β t x y hy] at h
    by_cases hy' : ∃ z' : Fˣ, ι z'=y'
    · obtain ⟨z',rfl⟩ := hy'
      rw [hin] at h
      exact False.elim (hout y hy ⟨Units.mk0 _ (hnonzero x' z'),(congrArg Prod.snd h).symm⟩)
    · rw [mixed_out_shift ι c d α β t x' y' hy'] at h
      exact Prod.ext (injective_mul_of_unit hC (congrArg Prod.fst h)) (injective_mul_of_unit hB (congrArg Prod.snd h))

noncomputable def changeSlope {A F : Type*} (x₀ : A) (α β : F) (x : A) : F :=
  by classical exact if x=x₀ then β else α

theorem changeSlope_apply {A F : Type*} (x₀ : A) (α β : F) :
    changeSlope x₀ α β x₀ = β := by simp [changeSlope]

theorem changeSlope_of_ne {A F : Type*} (x₀ x : A) (α β : F) (hx : x ≠ x₀) :
    changeSlope x₀ α β x = α := by simp [changeSlope,hx]

theorem changed_rows_match {A F : Type*} [CommRing A] [Field F]
    (c d x₀ x₁ : A) (α β : F) (s t : ℤ)
    (hC : IsUnit (c+t)) (hD : IsUnit (d+t))
    (hx : (c+s)*x₀ = (d+s)*x₁)
    (he : t ≠ s → (IsSquare (α+t) ↔ IsSquare (β+t)))
    (x x' : A) (h : (c+t)*x=(d+t)*x') :
    IsSquare (changeSlope x₀ α β x+t) ↔ IsSquare (changeSlope x₁ α β x'+t) := by
  by_cases hts : t=s
  · subst t
    have hxx : x=x₀ ↔ x'=x₁ := by
      constructor
      · intro hh
        subst x
        exact injective_mul_of_unit hD (h.symm.trans hx)
      · intro hh
        subst x'
        exact injective_mul_of_unit hC (h.trans hx.symm)
    by_cases hh : x=x₀
    · simp [changeSlope,hh,hxx.mp hh]
    · have hh' : x' ≠ x₁ := fun h => hh (hxx.mpr h)
      simp [changeSlope,hh,hh']
  · have hh := he hts
    by_cases h₀ : x=x₀ <;> by_cases h₁ : x'=x₁ <;>
      simp only [changeSlope,h₀,h₁,ite_true,ite_false]
    · exact hh.symm
    · exact hh
