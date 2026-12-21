import Target
import Assemble
import PrimitiveCombine

theorem panmagic_target_of_primitive
    (hprim : ∀ (n : ℕ) [NeZero n], 1 < n → Nat.Coprime n 6 → ∀ a b : ZMod n,
      AllowedFreq a b → PrimitiveFreq a b → FourierWitness a b) : wishpool_target_prop := by
  intro n hn h2 h3
  let _ : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  have h6 : Nat.Coprime n 6 := by
    rw [show 6=2*3 by decide, Nat.coprime_mul_iff_right]
    exact ⟨((Nat.prime_two.coprime_iff_not_dvd).mpr h2).symm,
      ((Nat.prime_three.coprime_iff_not_dvd).mpr h3).symm⟩
  change ∀ M : Matrix (ZMod n) (ZMod n) ℝ, M ∈ Submodule.span ℝ PanmagicGenerators ↔ IsPanmagic M
  exact panmagic_all_of_primitive hprim n hn h6

theorem wishpool_solution : wishpool_target_prop :=
  panmagic_target_of_primitive primitive_all_frequency
