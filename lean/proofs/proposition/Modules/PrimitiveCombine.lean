import CRT
import Lift
import PrimePower
import Mathlib.Data.Nat.Factorization.Basic
open Finset

theorem fourierWitness_swap {n : ℕ} [NeZero n] (a b : ZMod n) :
    FourierWitness b a → FourierWitness a b := by
  classical
  rintro ⟨f,hf,hc⟩
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf.1)
  let g := e.symm
  have hg (y : ZMod n) : f (g y) = y := e.apply_symm_apply y
  have he (x : ZMod n) : e x = f x := rfl
  refine ⟨g,⟨g.injective,?_,?_⟩,?_⟩
  · intro x y h
    apply g.injective
    apply hf.2.1
    change g x + f (g x) = g y + f (g y)
    rw [hg,hg,add_comm (g x),add_comm (g y)]
    exact h
  · intro x y h
    apply g.injective
    apply hf.2.2
    change g x - f (g x) = g y - f (g y)
    have hh : g x - x = g y - y := by linear_combination -h
    rwa [hg,hg]
  · intro h
    apply hc
    rw [← Equiv.sum_comp e (fun y => ZMod.stdAddChar (a*y+b*g y))] at h
    change (∑ x, ZMod.stdAddChar (a * e x + b * e.symm (e x))) = 0 at h
    simp only [Equiv.symm_apply_apply] at h
    simpa only [he, add_comm] using h

theorem crt_local_unit {A p e : ℕ} [NeZero (A*p^(e+1))] [Fact p.Prime]
    (hc : Nat.Coprime A (p^(e+1))) (a b : ZMod (A*p^(e+1)))
    (hp : PrimitiveFreq a b) :
    IsUnit (ZMod.chineseRemainder hc a).2 ∨ IsUnit (ZMod.chineseRemainder hc b).2 := by
  let E := ZMod.chineseRemainder hc
  have H (x : ZMod (A*p^(e+1))) :
      IsUnit (E x).2 ↔ ¬ p ∣ x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (by omega)
  change IsUnit (E a).2 ∨ IsUnit (E b).2
  simpa only [H, ← not_and_or] using
    hp p Fact.out ((dvd_pow_self p (by omega : e+1 ≠ 0)).trans (dvd_mul_left _ _))

theorem crt_allowed_witness {A p e : ℕ} [NeZero A] [Fact p.Prime]
    (hA : Nat.Coprime 6 A) (hp : 5 ≤ p)
    (E : ZMod (A*p^(e+1)) ≃+* ZMod A × ZMod (p^(e+1)))
    (a b : ZMod (A*p^(e+1)))
    (ha : AllowedFreq (E a).2 (E b).2)
    (hu : IsUnit (E a).2 ∨ IsUnit (E b).2) : FourierWitness a b := by
  obtain ⟨u,hu',hχ⟩ := injective_char_is_shift (crtRightChar E) (char_crt_right_injective E)
  have H := injective_mul_of_unit hu'
  obtain ⟨f,hf,hc⟩ := pp_primitive_freq hp (u*(E a).2) (u*(E b).2)
    (fun h => ha.1 (H (h.trans (mul_zero u).symm)))
    (fun h => ha.2.1 (H (h.trans (mul_zero u).symm)))
    (fun h => ha.2.2.1 (H h))
    (fun h => ha.2.2.2 (H (h.trans (mul_neg _ _).symm)))
    (hu.imp hu'.mul hu'.mul)
  apply crt_fiber_nonzero hA E a b ha.2.1 f hf
  simpa only [hχ, mul_add, mul_assoc] using hc

theorem crt_forbidden_witness {A p e : ℕ} [NeZero A] [Fact p.Prime]
    (hA : Nat.Coprime 6 A) (hp : 7 ≤ p) (hQ : Nat.Coprime 6 (p^(e+1)))
    (E : ZMod (A*p^(e+1)) ≃+* ZMod A × ZMod (p^(e+1)))
    (a b : ZMod (A*p^(e+1))) (ha : AllowedFreq a b)
    (hl : ¬ AllowedFreq (E a).2 (E b).2)
    (hu : IsUnit (E a).2 ∨ IsUnit (E b).2) : FourierWitness a b := by
  have solve (a' b' : ZMod (A*p^(e+1))) (ha' : AllowedFreq a' b')
      (s : ℤ) (hs : ValidShift s)
      (hl' : (E a').2 = (s : ZMod (p^(e+1))) * (E b').2)
      (hub : IsUnit (E b').2) : FourierWitness a' b' := by
    apply mixed_crt_nonzero hA hp hQ E a' b' s hs hl' hub
    intro heq
    have he : a' = (s : ZMod (A*p^(e+1))) * b' := by
      apply E.injective
      rw [map_mul, map_intCast]
      exact Prod.ext heq hl'
    rcases hs with rfl | rfl | rfl
    · exact ha'.1 (by simpa using he)
    · exact ha'.2.2.1 (by simpa using he)
    · exact ha'.2.2.2 (by simpa using he)
  have hu0 : ¬ IsUnit (0 : ZMod (p^(e+1))) := by
    have hp' : 1 < p := by omega
    have hpow : 1 < p^(e+1) := one_lt_pow₀ hp' (by omega)
    let _ : Fact (1 < p^(e+1)) := ⟨hpow⟩
    exact not_isUnit_zero
  simp only [AllowedFreq, not_and_or, not_ne_iff] at hl
  rcases hl with h | h | h | h
  · apply solve a b ha 0 (Or.inl rfl) (by simpa using h)
    exact hu.resolve_left (fun hu' => hu0 (h ▸ hu'))
  · apply fourierWitness_swap a b
    apply solve b a ⟨ha.2.1,ha.1,Ne.symm ha.2.2.1,?_⟩ 0 (Or.inl rfl) (by simpa using h)
    · exact hu.resolve_right (fun hu' => hu0 (h ▸ hu'))
    · intro hh
      exact ha.2.2.2 (by simpa using (congrArg Neg.neg hh).symm)
  · apply solve a b ha 1 (Or.inr (Or.inl rfl)) (by simpa using h)
    exact hu.elim (fun hu' => h ▸ hu') id
  · apply solve a b ha (-1) (Or.inr (Or.inr rfl)) (by simpa using h)
    exact hu.elim (fun hu' => by simpa only [IsUnit.neg_iff] using (h ▸ hu' : IsUnit (-(E b).2))) id

theorem prime_dvd_coprime_six_ge_five {n p : ℕ} (hp : p.Prime)
    (hd : p ∣ n) (h6 : Nat.Coprime n 6) : 5 ≤ p := by
  by_contra! h
  have hlo := hp.two_le
  interval_cases p
  · exact (Nat.Prime.dvd_iff_not_coprime (by decide : Nat.Prime 2)).mp (by decide)
      (h6.coprime_dvd_left hd)
  · exact (Nat.Prime.dvd_iff_not_coprime (by decide : Nat.Prime 3)).mp (by decide)
      (h6.coprime_dvd_left hd)
  · exact (by decide : ¬ Nat.Prime 4) hp

theorem primitive_all_frequency (n : ℕ) [NeZero n] (hn : 1 < n)
    (h6 : Nat.Coprime n 6) (a b : ZMod n) (ha : AllowedFreq a b)
    (hprim : PrimitiveFreq a b) : FourierWitness a b := by
  classical
  by_cases hbig : ∃ q, q.Prime ∧ q ∣ n ∧ 7 ≤ q
  · obtain ⟨q,hq,hqn,hq7⟩ := hbig
    have hpos := hq.factorization_pos_of_dvd (NeZero.ne n) hqn
    obtain ⟨e,he⟩ : ∃ e, n.factorization q = e+1 := ⟨n.factorization q-1, by omega⟩
    let A := ordCompl[q] n
    have hA0 : A ≠ 0 := Nat.ne_of_gt (Nat.ordCompl_pos q (NeZero.ne n))
    have hc : A.Coprime (q^(e+1)) :=
      (Nat.coprime_pow_right_iff (by omega) _ _).mpr (Nat.coprime_ordCompl hq (NeZero.ne n)).symm
    have hn' : n = A*q^(e+1) := by
      rw [← he, mul_comm]
      exact (Nat.ordProj_mul_ordCompl_eq_self n q).symm
    have hA : Nat.Coprime 6 A := (h6.coprime_dvd_left (Nat.ordCompl_dvd n q)).symm
    have hQ : Nat.Coprime 6 (q^(e+1)) := (h6.coprime_dvd_left (by simpa [he] using Nat.ordProj_dvd n q)).symm
    clear he hpos hqn hn h6
    generalize hAeq : A = A' at hn' hc hA0 hA
    subst n
    let _ : NeZero A' := ⟨hA0⟩
    let _ : Fact q.Prime := ⟨hq⟩
    let E := ZMod.chineseRemainder hc
    have hu := crt_local_unit hc a b hprim
    by_cases hlocal : AllowedFreq (E a).2 (E b).2
    · exact crt_allowed_witness hA (by omega : 5 ≤ q) E a b hlocal hu
    · exact crt_forbidden_witness hA hq7 hQ E a b ha hlocal hu
  · have hprime (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p = 5 := by
      have hlo := prime_dvd_coprime_six_ge_five hp hd h6
      have hhi : p < 7 := by
        by_contra! h
        exact hbig ⟨p,hp,hd,h⟩
      interval_cases p
      · rfl
      · exact False.elim ((by decide : ¬ Nat.Prime 6) hp)
    have hp5 := hprime n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
    have h5 : 5 ∣ n := hp5 ▸ Nat.minFac_dvd n
    have hpow : 5 ^ n.factorization 5 = n := by
      have hcompl : ordCompl[5] n = 1 := by
        by_contra h
        have hp := Nat.minFac_prime h
        have hd := Nat.minFac_dvd (ordCompl[5] n)
        have heq := hprime _ hp (hd.trans (Nat.ordCompl_dvd n 5))
        exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) (NeZero.ne n) (by rwa [heq] at hd)
      simpa [hcompl] using Nat.ordProj_mul_ordCompl_eq_self n 5
    have hpos := (by decide : Nat.Prime 5).factorization_pos_of_dvd (NeZero.ne n) h5
    let e := n.factorization 5 - 1
    have he : n.factorization 5 = e+1 := by dsimp [e]; omega
    have hn' : n = 5^(e+1) := by rw [← he, hpow]
    generalize heq : e = e' at hn'
    subst n
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hu (x : ZMod (5^(e'+1))) : IsUnit x ↔ ¬ 5 ∣ x.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact ZMod.isUnit_natCast_iff_not_dvd_pow (by decide) (by omega)
    have huv : IsUnit a ∨ IsUnit b := by
      rw [hu,hu,← not_and_or]
      exact hprim 5 (by decide) (dvd_pow_self 5 (by omega))
    exact pp_primitive_freq (by decide) a b ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 huv
