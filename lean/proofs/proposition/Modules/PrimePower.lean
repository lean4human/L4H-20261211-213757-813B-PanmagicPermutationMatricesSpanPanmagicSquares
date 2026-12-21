import CRT
open Matrix Finset

theorem weighted_fiber_zero {R : Type*} [Fintype R] (w f : R → ℂ)
    (h : ∀ v : ℂ, (∑ x ∈ (Finset.univ.filter (fun x => w x=v)), f x)=0) :
    (∑ x, w x*f x)=0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun x : R => Finset.mem_image_of_mem w) (fun x => w x*f x)]
  apply Finset.sum_eq_zero
  intro v _
  have he : (∑ x ∈ Finset.univ.filter (fun x => w x=v), w x*f x) =
      v * ∑ x ∈ Finset.univ.filter (fun x => w x=v), f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
  rw [he,h,mul_zero]

theorem invariant_separating_subset {n : ℕ} [NeZero n] (H : Subgroup (ZMod n)ˣ)
    (k l : ZMod n) (hkl : ∀ u : H, ((u : (ZMod n)ˣ) : ZMod n)*k ≠ l) :
    ∃ S : Finset (ZMod n),
      (∀ u : H, ∀ x : ZMod n, (((u : (ZMod n)ˣ) : ZMod n)*x ∈ S ↔ x ∈ S)) ∧
      (∑ x ∈ S, (ZMod.stdAddChar (k*x)-ZMod.stdAddChar (l*x))) ≠ 0 := by
  classical
  let w (x : ZMod n) : ℂ := ∑ u : H, ZMod.stdAddChar (-(k*((u : (ZMod n)ˣ) : ZMod n)*x))
  let f (x : ZMod n) := ZMod.stdAddChar (k*x)-ZMod.stdAddChar (l*x)
  have hw (u : H) (x : ZMod n) : w (((u : (ZMod n)ˣ) : ZMod n)*x)=w x := by
    unfold w
    apply Fintype.sum_equiv (Equiv.mulRight u)
    intro v
    congr 1
    change -(k*↑(↑v : (ZMod n)ˣ)*(↑(↑u : (ZMod n)ˣ)*x)) = -(k*↑(↑(v*u) : (ZMod n)ˣ)*x)
    simp only [Subgroup.coe_mul,Units.val_mul]
    ring
  have hnonzero : (∑ x, w x*f x) ≠ 0 := by
    intro h
    simp only [w,f,Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    have he (u : H) (x : ZMod n) :
        ZMod.stdAddChar (-(k*((u : (ZMod n)ˣ) : ZMod n)*x)) *
          (ZMod.stdAddChar (k*x)-ZMod.stdAddChar (l*x)) =
        ZMod.stdAddChar ((k-k*((u : (ZMod n)ˣ) : ZMod n))*x) -
          ZMod.stdAddChar ((l-k*((u : (ZMod n)ˣ) : ZMod n))*x) := by
      rw [mul_sub,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 2 <;> ring
    simp_rw [he,Finset.sum_sub_distrib,char_sum] at h
    have hzero (u : H) : l-k*((u : (ZMod n)ˣ) : ZMod n) ≠ 0 := by
      intro hh
      exact hkl u (by linear_combination -hh)
    simp [hzero] at h
    have hh := congrArg Complex.re h
    change Complex.reCLM _ = 0 at hh
    rw [map_sum] at hh
    have hle : (n:ℝ) ≤ ∑ u : H, (if k-k*((u : (ZMod n)ˣ) : ZMod n)=0 then (n:ℂ) else 0).re := by
      calc
        _ = (if k-k*(((1:H) : (ZMod n)ˣ) : ZMod n)=0 then (n:ℂ) else 0).re := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun u : H => (if k-k*((u : (ZMod n)ˣ) : ZMod n)=0 then (n:ℂ) else 0).re) (fun u _ => by split_ifs <;> simp) (Finset.mem_univ (1:H))
    change (∑ u : H, (if k-k*((u : (ZMod n)ˣ) : ZMod n)=0 then (n:ℂ) else 0).re) = 0 at hh
    rw [hh] at hle
    exact (not_le_of_gt (by exact_mod_cast NeZero.pos n : (0:ℝ)<n)) hle
  by_contra! h
  apply hnonzero
  apply weighted_fiber_zero w f
  intro v
  apply h (Finset.univ.filter (fun x => w x=v))
  intro u x
  simp [hw]

noncomputable def twoSlope {n : ℕ} [NeZero n] (c d : ZMod n) (S : Finset (ZMod n)) (x : ZMod n) : ZMod n :=
  if x∈S then c*x else d*x

theorem two_slope_panperm {n : ℕ} [NeZero n] (c d : ZMod n) (S : Finset (ZMod n))
    (H : Subgroup (ZMod n)ˣ)
    (hS : ∀ u : H, ∀ x : ZMod n, (((u : (ZMod n)ˣ) : ZMod n)*x ∈ S ↔ x∈S))
    (hunit : ∀ t : ZMod n, ValidShift t → IsUnit (c+t) ∧ IsUnit (d+t))
    (hH : ∀ t : ZMod n, ValidShift t → ∃ u : H, c+t=(d+t)*((u : (ZMod n)ˣ) : ZMod n)) :
    PanPerm (twoSlope c d S) := by
  apply (panperm_iff_shifts _).mpr
  intro t ht x y h
  obtain ⟨hc,hd⟩ := hunit t ht
  obtain ⟨u,hu⟩ := hH t ht
  change twoSlope c d S x+t*x=twoSlope c d S y+t*y at h
  by_cases hx : x∈S <;> by_cases hy : y∈S
  · simp only [twoSlope,hx,hy,ite_true] at h
    apply injective_mul_of_unit hc
    dsimp
    linear_combination h
  · simp only [twoSlope,hx,hy,ite_true,ite_false] at h
    have hxy : ((u : (ZMod n)ˣ) : ZMod n)*x=y := by
      apply injective_mul_of_unit hd
      dsimp
      linear_combination h - x*hu
    exact False.elim (hy (hxy ▸ (hS u x).mpr hx))
  · simp only [twoSlope,hx,hy,ite_true,ite_false] at h
    have hxy : ((u : (ZMod n)ˣ) : ZMod n)*y=x := by
      apply injective_mul_of_unit hd
      dsimp
      linear_combination -h - y*hu
    exact False.elim (hx (hxy ▸ (hS u y).mpr hy))
  · simp only [twoSlope,hx,hy,ite_false] at h
    apply injective_mul_of_unit hd
    dsimp
    linear_combination h

theorem two_slope_coeff {n : ℕ} [NeZero n] (a b c d : ZMod n) (S : Finset (ZMod n)) :
    (∑ x, ZMod.stdAddChar (a*x+b*twoSlope c d S x)) =
      (∑ x, ZMod.stdAddChar ((a+b*d)*x)) +
      ∑ x ∈ S, (ZMod.stdAddChar ((a+b*c)*x)-ZMod.stdAddChar ((a+b*d)*x)) := by
  classical
  have he (x : ZMod n) :
      ZMod.stdAddChar (a*x+b*twoSlope c d S x) =
        ZMod.stdAddChar ((a+b*d)*x) +
          (if x∈S then ZMod.stdAddChar ((a+b*c)*x)-ZMod.stdAddChar ((a+b*d)*x) else 0) := by
    by_cases hx : x∈S
    · simp only [twoSlope,hx,ite_true]
      rw [show a*x+b*(c*x)=(a+b*c)*x by ring]
      ring
    · simp only [twoSlope,hx,ite_false,add_zero]
      congr 1
      ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.sum_filter]
  simp

theorem primePower_unit_iff {p e : ℕ} [Fact p.Prime]
    (x : ZMod (p^(e+1))) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (by omega : e+1 ≠ 0)) (ZMod p) x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega), map_natCast]
  exact not_congr (ZMod.natCast_eq_zero_iff _ _).symm

theorem pp_roots_reduction_inj {p e : ℕ} [Fact p.Prime]
    (u v : rootsOfUnity (p-1) (ZMod (p^(e+1))))
    (h : ZMod.castHom (dvd_pow_self p (by omega : e+1 ≠ 0)) (ZMod p) (u : (ZMod (p^(e+1)))ˣ) =
      ZMod.castHom (dvd_pow_self p (by omega : e+1 ≠ 0)) (ZMod p) (v : (ZMod (p^(e+1)))ˣ)) :
    u=v := by
  let F := ZMod.unitsMap (dvd_pow_self p (by omega : e+1 ≠ 0))
  have hmap : F (u : (ZMod (p^(e+1)))ˣ) = F (v : (ZMod (p^(e+1)))ˣ) := Units.ext h
  let w := (u : (ZMod (p^(e+1)))ˣ) * (v : (ZMod (p^(e+1)))ˣ)⁻¹
  have hw : w ∈ F.ker := by
    rw [MonoidHom.mem_ker]
    simp [w,hmap]
  have hcard := Subgroup.card_ker_mul_card_of_surjective (f := F) (ZMod.unitsMap_surjective _)
  rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),Nat.card_eq_fintype_card (α := (ZMod (p^(e+1)))ˣ),
    ZMod.card_units_eq_totient,ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime),Nat.totient_prime_pow_succ (Fact.out : p.Prime)] at hcard
  have hcard' : Nat.card F.ker = p^e := Nat.eq_of_mul_eq_mul_right (by have := (Fact.out : p.Prime).two_le; omega) hcard
  have hw1 : w^(p-1)=1 := (mem_rootsOfUnity _ _).mp ((rootsOfUnity (p-1) (ZMod (p^(e+1)))).mul_mem u.property ((rootsOfUnity _ _).inv_mem v.property))
  have hw2 : w^(p^e)=1 := by
    have hh := pow_card_eq_one' (x := (⟨w,hw⟩ : F.ker))
    rw [hcard'] at hh
    exact congrArg Subtype.val hh
  have hcop : Nat.Coprime (p-1) (p^e) := ((Nat.coprime_self_sub_left (by have := (Fact.out : p.Prime).two_le; omega : 1 ≤ p)).mpr (Nat.coprime_one_left p)).pow_right e
  have horder : orderOf w ∣ 1 := by
    have h' := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hw1) (orderOf_dvd_of_pow_eq_one hw2)
    rwa [hcop] at h'
  have hwo : w=1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp horder)
  apply Subtype.ext
  exact mul_inv_eq_one.mp hwo

theorem pp_primitive_freq {p e : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (a b : ZMod (p^(e+1)))
    (ha : a≠0) (hb : b≠0) (hab : a≠b) (han : a≠-b)
    (hprim : IsUnit a ∨ IsUnit b) :
    ∃ f : ZMod (p^(e+1)) → ZMod (p^(e+1)), PanPerm f ∧
      (∑ x, ZMod.stdAddChar (a*x+b*f x)) ≠ 0 := by
  classical
  let R := ZMod (p^(e+1))
  let ρ : R →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : e+1≠0)) _
  have hu (x : R) : IsUnit x ↔ ρ x≠0 := primePower_unit_iff x
  have hprim' : ρ a≠0 ∨ ρ b≠0 := hprim.imp (hu _).mp (hu _).mp
  by_cases hgood : ρ a≠0 ∧ ρ b≠0 ∧ ρ a≠ρ b ∧ ρ a≠-ρ b
  · obtain ⟨v,hv⟩ := (hu b).mpr hgood.2.1
    let f (x : R) := (-a*(↑v⁻¹:R))*x
    have hfv : (-a*(↑v⁻¹:R))*b = -a := by rw [← hv,mul_assoc,Units.inv_mul,mul_one]
    refine ⟨f,?_,?_⟩
    · apply (panperm_iff_shifts _).mpr
      intro t ht
      have hunit : IsUnit (-a*(↑v⁻¹:R)+t) := by
        apply (hu _).mpr
        intro hz
        have hh := congrArg ρ hfv
        have hhh := congrArg (fun x : ZMod p => x*ρ b) hz
        simp only [map_add,map_mul,map_neg,zero_mul] at hh hhh
        have he : ρ a=ρ t*ρ b := by linear_combination hh-hhh
        rcases ht with ht|ht|ht
        · rw [ht,map_zero,zero_mul] at he
          exact hgood.1 he
        · rw [ht,map_one,one_mul] at he
          exact hgood.2.2.1 he
        · rw [ht,map_neg,map_one,neg_mul,one_mul] at he
          exact hgood.2.2.2 he
      intro x y h
      apply injective_mul_of_unit hunit
      change (-a*↑v⁻¹+t)*x=(-a*↑v⁻¹+t)*y
      change (-a*↑v⁻¹)*x+t*x=(-a*↑v⁻¹)*y+t*y at h
      linear_combination h
    · unfold f
      have hh (x : R) : a*x+b*(-a*↑v⁻¹*x)=0 := by linear_combination x*hfv
      simp_rw [hh]
      simp [(Fact.out : p.Prime).ne_zero]
  · have hp2 : (2 : ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have := Nat.le_of_dvd (by decide : 0<2) hd
      omega
    have hp21 : (2:ZMod p) ≠ 1 := by
      intro h
      have h' : (1:ZMod p)=0 := by linear_combination h
      exact one_ne_zero h'
    have hp2n : (2:ZMod p) ≠ -1 := by
      intro h
      have h' : ((3:ℕ):ZMod p)=0 := by push_cast; linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by decide : 0<3) h'
      omega
    obtain ⟨u,hu2⟩ := (hu (2:R)).mpr (by rw [map_ofNat]; exact hp2)
    let r := u^(p^e)
    have hr : ρ (r:R) = 2 := by
      simp only [r,Units.val_pow_eq_pow_val,hu2,map_pow,map_ofNat]
      exact ZMod.pow_card_pow _
    let H := rootsOfUnity (p-1) R
    have hrH : r ∈ H := by
      apply (mem_rootsOfUnity _ _).mpr
      dsimp [r]
      rw [← pow_mul,← Nat.totient_prime_pow_succ (Fact.out : p.Prime) e,← ZMod.card_units_eq_totient]
      exact pow_card_eq_one
    let rH : H := ⟨r,hrH⟩
    have hnH : (-1:Rˣ) ∈ H := by
      apply (mem_rootsOfUnity _ _).mpr
      have hodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      obtain ⟨k,hk⟩ := hodd
      have hev : Even (p-1) := ⟨k,by omega⟩
      exact hev.neg_one_pow
    let nH : H := ⟨-1,hnH⟩
    obtain ⟨v,hv⟩ := (hu ((r:R)-1)).mpr (by rw [map_sub,hr,map_one]; exact sub_ne_zero.mpr hp21)
    let c : R := ((r:R)+1)*(↑v⁻¹:R)
    have hce : c*((r:R)-1) = (r:R)+1 := by
      rw [← hv]
      dsimp [c]
      rw [mul_assoc,Units.inv_mul,mul_one]
    have hcρ : ρ c = 3 := by
      have hh := congrArg ρ hce
      rw [map_mul,map_sub,map_add,hr,map_one] at hh
      linear_combination hh
    have hc0 : ρ c ≠ 0 := by
      rw [hcρ]
      change ((3:ℕ):ZMod p) ≠ 0
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
      have := Nat.le_of_dvd (by decide : 0<3) hd
      omega
    have hc1 : ρ c ≠ 1 := by
      rw [hcρ]
      exact fun h => hp2 (by linear_combination h)
    have hcn : ρ c ≠ -1 := by
      rw [hcρ]
      intro h
      have h' : (2:ZMod p)*(2:ZMod p) = 0 := by linear_combination h
      exact (mul_ne_zero hp2 hp2) h'
    have hcunit (t : R) (ht : ValidShift t) : IsUnit (c+t) ∧ IsUnit (-c+t) := by
      constructor <;> apply (hu _).mpr <;> intro h
      all_goals rcases ht with rfl|rfl|rfl
      all_goals simp only [map_add,map_neg,map_one,add_zero] at h
      · exact hc0 h
      · exact hcn (by linear_combination h)
      · exact hc1 (by linear_combination h)
      · exact hc0 (by linear_combination -h)
      · exact hc1 (by linear_combination -h)
      · exact hcn (by linear_combination -h)
    have hratio (t : R) (ht : ValidShift t) : ∃ u : H, c+t=(-c+t)*((u:Rˣ):R) := by
      rcases ht with rfl|rfl|rfl
      · exact ⟨nH,by change c+0=(-c+0)*(-1); ring⟩
      · refine ⟨nH*rH,?_⟩
        change c+1=(-c+1)*(-1*(r:R))
        linear_combination -hce
      · refine ⟨nH*rH⁻¹,?_⟩
        change c+(-1)=(-c+(-1))*(-1*(↑r⁻¹:R))
        apply injective_mul_of_unit r.isUnit
        dsimp
        have hrinv : (r:R)*(↑r⁻¹:R)=1 := Units.mul_inv r
        linear_combination hce - (c+1)*hrinv
    let k := a+b*c
    let l := a-b*c
    have hbad : ρ a=0 ∨ ρ b=0 ∨ ρ a=ρ b ∨ ρ a= -ρ b := by tauto
    have hred : ρ k≠0 ∧ ρ l≠0 := by
      rcases hbad with h|h|h|h
      · have hb' : ρ b≠0 := hprim'.resolve_left (not_not_intro h)
        simp [k,l,h,map_sub,hb',hc0]
      · have ha' : ρ a≠0 := hprim'.resolve_right (not_not_intro h)
        simp [k,l,h,ha']
      · have hb' : ρ b≠0 := by intro hz; exact hprim'.elim (fun h' => h' (h.trans hz)) (fun h' => h' hz)
        constructor <;> intro hz
        · have hh : ρ b*(1+ρ c)=0 := by simpa [k,h,map_add,map_mul,mul_add] using hz
          exact hcn (by linear_combination (mul_eq_zero.mp hh).resolve_left hb')
        · have hh : ρ b*(1-ρ c)=0 := by simpa [l,h,map_sub,map_mul,mul_sub] using hz
          exact hc1 (by linear_combination -(mul_eq_zero.mp hh).resolve_left hb')
      · have hb' : ρ b≠0 := by intro hz; exact hprim'.elim (fun h' => h' (by rw [h,hz,neg_zero])) (fun h' => h' hz)
        constructor <;> intro hz
        · have hh : ρ b*(ρ c-1)=0 := by
            simp only [k,map_add,map_mul,h] at hz
            linear_combination hz
          exact hc1 (by linear_combination (mul_eq_zero.mp hh).resolve_left hb')
        · have hh : ρ b*(1+ρ c)=0 := by
            simp only [l,map_sub,map_mul,h] at hz
            linear_combination -hz
          exact hcn (by linear_combination (mul_eq_zero.mp hh).resolve_left hb')
    have hHsep : ∀ u : H, ((u:Rˣ):R)*k≠l := by
      intro z hz
      have hz' := congrArg ρ hz
      rw [map_mul] at hz'
      have identify (w : H) (hw : ρ ((w:Rˣ):R)*ρ k=ρ l) : z=w := by
        apply pp_roots_reduction_inj
        exact mul_right_cancel₀ hred.1 (hz'.trans hw.symm)
      rcases hbad with hh|hh|hh|hh
      · have hz0 : z=nH := identify nH (by change ρ (-1:R)*ρ k=ρ l; simp [k,l,hh,map_sub,map_mul])
        rw [hz0] at hz
        change (-1:R)*(a+b*c)=a-b*c at hz
        exact ha (injective_mul_of_unit ((hu (2:R)).mpr (by rw [map_ofNat]; exact hp2)) (by dsimp; linear_combination -hz))
      · have hz0 : z=1 := identify 1 (by change ρ (1:R)*ρ k=ρ l; simp [k,l,hh])
        rw [hz0] at hz
        change (1:R)*(a+b*c)=a-b*c at hz
        have hu' : IsUnit ((2:R)*c) := ((hu (2:R)).mpr (by rw [map_ofNat]; exact hp2)).mul ((hu c).mpr hc0)
        exact hb (injective_mul_of_unit hu' (by dsimp; linear_combination hz))
      · have hz0 : z=nH*rH⁻¹ := identify _ (by
          change ρ (-1*(↑r⁻¹:R))*ρ k=ρ l
          have hri : ρ (↑r⁻¹:R)*2=1 := by
            have h' := congrArg ρ (Units.inv_mul r)
            simpa only [map_mul,hr,map_one] using h'
          simp only [map_mul,map_neg,map_one,k,l,map_add,map_sub,hh,hcρ]
          linear_combination (ρ b)*(-2)*hri)
        rw [hz0] at hz
        change (-1*(↑r⁻¹:R))*(a+b*c)=a-b*c at hz
        have hrinv : (r:R)*(↑r⁻¹:R)=1 := Units.mul_inv r
        have he : (a-b)*((r:R)+1)=0 := by linear_combination -(r:R)*hz + b*hce - (a+b*c)*hrinv
        have hrunit : IsUnit ((r:R)+1) := (hu _).mpr (by rw [map_add,hr,map_one]; exact fun h => hp2n (by linear_combination h))
        apply hab
        apply sub_eq_zero.mp
        apply injective_mul_of_unit hrunit
        dsimp
        linear_combination he
      · have hz0 : z=nH*rH := identify _ (by
          change ρ (-1*(r:R))*ρ k=ρ l
          rw [map_mul,map_neg,map_one,hr]
          simp only [k,l,map_add,map_sub,map_mul,hh,hcρ]
          ring)
        rw [hz0] at hz
        change (-1*(r:R))*(a+b*c)=a-b*c at hz
        have he : (a+b)*((r:R)+1)=0 := by linear_combination -hz - b*hce
        have hrunit : IsUnit ((r:R)+1) := (hu _).mpr (by rw [map_add,hr,map_one]; exact fun h => hp2n (by linear_combination h))
        apply han
        apply eq_neg_of_add_eq_zero_left
        apply injective_mul_of_unit hrunit
        dsimp
        linear_combination he
    obtain ⟨S,hS,hcoeff⟩ := invariant_separating_subset H k l hHsep
    refine ⟨twoSlope c (-c) S,two_slope_panperm _ _ _ H hS hcunit hratio,?_⟩
    rw [two_slope_coeff]
    have hl : a+b*(-c)=l := by dsimp [l]; ring
    rw [hl,char_sum,ite_eq_right (fun h => hred.2 (by rw [h,map_zero])),zero_add]
    exact hcoeff
