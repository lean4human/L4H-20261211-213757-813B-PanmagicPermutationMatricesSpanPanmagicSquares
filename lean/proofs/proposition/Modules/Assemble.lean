import Lift

open Matrix Finset

theorem panmagic_all_of_primitive
    (hprim : ∀ (n : ℕ) [NeZero n], 1 < n → Nat.Coprime n 6 → ∀ a b : ZMod n,
      AllowedFreq a b → PrimitiveFreq a b → FourierWitness a b)
    (n : ℕ) [NeZero n] (hn : 1 < n) (h6 : Nat.Coprime n 6)
    (M : Matrix (ZMod n) (ZMod n) ℝ) :
    M ∈ Submodule.span ℝ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ)) ↔ IsPanmagic M := by
  refine ⟨fun h => panmagic_span_le h, ?_⟩
  intro hM
  apply panmagic_span_of_fourier _ M hM
  intro a b hab
  rcases hab with ⟨rfl,rfl⟩ | hab
  · let f : ZMod n → ZMod n := fun x => 2*x
    have h2 : IsUnit (2 : ZMod n) := by
      rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
      exact (h6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    have h3 : IsUnit (3 : ZMod n) := by
      rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
      exact (h6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
    have hf : PanPerm f := by
      rw [panperm_iff_shifts]
      rintro t (rfl|rfl|rfl)
      · simpa [f] using injective_mul_of_unit h2
      · have hs : ∀ x : ZMod n, f x+1*x=3*x := by intro x; dsimp [f]; ring
        simpa only [hs] using injective_mul_of_unit h3
      · have hs : ∀ x : ZMod n, f x+(-1)*x=x := by intro x; dsimp [f]; ring
        intro x y h; simpa only [hs] using h
    obtain ⟨P,hP,hcoeff⟩ := panperm_graph_generator f hf
    refine ⟨P,hP,?_⟩
    rw [hcoeff]
    simp [ZMod.card,show (n : ℂ) ≠ 0 by exact_mod_cast NeZero.ne n]
  · obtain ⟨f,hf,hcoeff⟩ := lift_primitive_freq hprim n hn h6 a b hab
    obtain ⟨P,hP,hPcoeff⟩ := panperm_graph_generator f hf
    exact ⟨P,hP,by simpa only [hPcoeff] using hcoeff⟩
