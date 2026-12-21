import Mathlib
open Matrix Finset
open scoped Matrix

def IsPanmagic {p : ℕ} [NeZero p] (M : Matrix (ZMod p) (ZMod p) ℝ) : Prop :=
  ∃ s : ℝ,
    (∀ i : ZMod p, ∑ j : ZMod p, M i j = s) ∧
    (∀ j : ZMod p, ∑ i : ZMod p, M i j = s) ∧
    (∀ k : ZMod p, ∑ i : ZMod p, M i (i-k) = s) ∧
    (∀ k : ZMod p, ∑ i : ZMod p, M i (k-i) = s)

def PanmagicGenerators {p : ℕ} [NeZero p] : Set (Matrix (ZMod p) (ZMod p) ℝ) :=
  {P | ∃ σ : Equiv.Perm (ZMod p), P = (σ.permMatrix ℝ).transpose ∧ IsPanmagic P}

theorem panmagic_zero {p : ℕ} [NeZero p] : IsPanmagic (0 : Matrix (ZMod p) (ZMod p) ℝ) := by
  exact ⟨0,by simp,by simp,by simp,by simp⟩

theorem panmagic_add {p : ℕ} [NeZero p] {M N : Matrix (ZMod p) (ZMod p) ℝ}
    (hM : IsPanmagic M) (hN : IsPanmagic N) : IsPanmagic (M+N) := by
  obtain ⟨s,hr,hc,hd,ha⟩ := hM
  obtain ⟨t,jr,jc,jd,ja⟩ := hN
  exact ⟨s+t,by simp [Finset.sum_add_distrib,hr,jr],by simp [Finset.sum_add_distrib,hc,jc],
    by simp [Finset.sum_add_distrib,hd,jd],by simp [Finset.sum_add_distrib,ha,ja]⟩

theorem panmagic_smul {p : ℕ} [NeZero p] (r : ℝ) {M : Matrix (ZMod p) (ZMod p) ℝ}
    (hM : IsPanmagic M) : IsPanmagic (r • M) := by
  obtain ⟨s,hr,hc,hd,ha⟩ := hM
  exact ⟨r*s,by simp [Matrix.smul_apply,← Finset.mul_sum,hr],by simp [Matrix.smul_apply,← Finset.mul_sum,hc],
    by simp [Matrix.smul_apply,← Finset.mul_sum,hd],by simp [Matrix.smul_apply,← Finset.mul_sum,ha]⟩

def panmagicSubmodule {p : ℕ} [NeZero p] : Submodule ℝ (Matrix (ZMod p) (ZMod p) ℝ) where
  carrier := {M | IsPanmagic M}
  zero_mem' := panmagic_zero
  add_mem' := panmagic_add
  smul_mem' := panmagic_smul

theorem panmagic_span_le {p : ℕ} [NeZero p] :
    Submodule.span ℝ (PanmagicGenerators : Set (Matrix (ZMod p) (ZMod p) ℝ)) ≤ panmagicSubmodule := by
  apply Submodule.span_le.mpr
  rintro M ⟨σ,hσ,hM⟩
  exact hM
