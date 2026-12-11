import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 1 < n), ¬ (2 ∣ n) → ¬ (3 ∣ n) →
    letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
    let panmagic : Matrix (ZMod n) (ZMod n) ℝ → Prop := fun M =>
      ∃ s : ℝ,
        (∀ i : ZMod n, Finset.sum Finset.univ (fun j : ZMod n => M i j) = s) ∧
        (∀ j : ZMod n, Finset.sum Finset.univ (fun i : ZMod n => M i j) = s) ∧
        (∀ k : ZMod n, Finset.sum Finset.univ (fun i : ZMod n => M i (i - k)) = s) ∧
        (∀ k : ZMod n, Finset.sum Finset.univ (fun i : ZMod n => M i (k - i)) = s)
    let generators : Set (Matrix (ZMod n) (ZMod n) ℝ) :=
      {P | ∃ σ : Equiv.Perm (ZMod n),
        P = (σ.permMatrix ℝ).transpose ∧ panmagic P}
    ∀ M : Matrix (ZMod n) (ZMod n) ℝ,
      M ∈ Submodule.span ℝ generators ↔ panmagic M
