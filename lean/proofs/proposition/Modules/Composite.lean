import FourierSpan
open Matrix Finset

def permCert {n : ℕ} (σ : Fin n → Fin n) : Prop :=
  Function.Injective σ ∧
  Function.Injective (fun i => (i + σ i)) ∧
  Function.Injective (fun i => (i - σ i))

noncomputable def certMatrix {n : ℕ} [NeZero n] (σ : Fin n → Fin n) : Matrix (ZMod n) (ZMod n) ℝ :=
  fun i j => if j = certToZMod σ i then 1 else 0

theorem cert_zmod_perm {n : ℕ} [NeZero n] (σ : Fin n → Fin n) (h : permCert σ) :
    Function.Injective (certToZMod σ) ∧
    Function.Injective (fun i => i + certToZMod σ i) ∧
    Function.Injective (fun i => i - certToZMod σ i) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  let e := ZMod.finEquiv n
  refine ⟨?_,?_,?_⟩
  · exact e.injective.comp (h₁.comp e.symm.injective)
  · have hh : (fun i => i + certToZMod σ i) = e ∘ (fun i => i+σ i) ∘ e.symm := by
      funext i
      simp [certToZMod,e]
    rw [hh]
    exact e.injective.comp (h₂.comp e.symm.injective)
  · have hh : (fun i => i - certToZMod σ i) = e ∘ (fun i => i-σ i) ∘ e.symm := by
      funext i
      simp [certToZMod,e]
    rw [hh]
    exact e.injective.comp (h₃.comp e.symm.injective)

theorem sum_bijective_delta {F : Type*} [Fintype F] [DecidableEq F] (f : F → F)
    (hf : Function.Injective f) (j : F) :
    ∑ i : F, (if f i=j then (1:ℝ) else 0) = 1 := by
  classical
  let e := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have he : ∑ i : F, (if f i=j then (1:ℝ) else 0) = ∑ k : F, (if k=j then (1:ℝ) else 0) := by
    apply Fintype.sum_equiv e
    intro i
    rfl
  rw [he]
  simp

theorem cert_matrix_generator {n : ℕ} [NeZero n] (σ : Fin n → Fin n) (h : permCert σ) :
    certMatrix σ ∈ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ)) := by
  classical
  obtain ⟨h₁,h₂,h₃⟩ := cert_zmod_perm σ h
  let e : Equiv.Perm (ZMod n) := Equiv.ofBijective _ ⟨h₁,Finite.surjective_of_injective h₁⟩
  refine ⟨e⁻¹,?_,1,?_,?_,?_,?_⟩
  · rw [Matrix.transpose_permMatrix,inv_inv]
    ext i j
    simp [certMatrix,Equiv.Perm.permMatrix,e,eq_comm]
    rfl
  · intro i
    simp [certMatrix]
  · intro j
    simpa [certMatrix,eq_comm] using sum_bijective_delta _ h₁ j
  · intro k
    rw [← sum_bijective_delta _ h₃ k]
    apply Finset.sum_congr rfl
    intro i _
    unfold certMatrix
    congr 1
    apply propext
    constructor <;> intro h' <;> linear_combination h'
  · intro k
    rw [← sum_bijective_delta _ h₂ k]
    apply Finset.sum_congr rfl
    intro i _
    unfold certMatrix
    congr 1
    apply propext
    constructor <;> intro h' <;> linear_combination -h'

theorem cert_matrix_coeff {n : ℕ} [NeZero n] (σ : Fin n → Fin n) (a b : ZMod n) :
    matrixCoeff (complexMatrix (certMatrix σ)) a b = ∑ i, ZMod.stdAddChar (a*i+b*certToZMod σ i) := by
  unfold matrixCoeff
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (certToZMod σ i)]
  · simp [complexMatrix,certMatrix]
  · intro j _ hj
    simp [complexMatrix,certMatrix,hj]
  · simp
