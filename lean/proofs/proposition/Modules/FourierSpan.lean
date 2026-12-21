import FourierTransfer
import Prime
open Matrix Finset
open scoped Matrix

noncomputable def complexMatrix {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℝ) :
    Matrix (ZMod n) (ZMod n) ℂ := fun i j => (M i j : ℂ)

noncomputable def realMatrix {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℝ := fun i j => (M i j).re

noncomputable def complexGen {n : ℕ} [NeZero n] : Set (Matrix (ZMod n) (ZMod n) ℂ) :=
  complexMatrix '' PanmagicGenerators

theorem complex_span_real {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℂ)
    (hM : M ∈ Submodule.span ℂ (complexGen : Set (Matrix (ZMod n) (ZMod n) ℂ))) :
    ∀ z : ℂ, realMatrix (z • M) ∈ Submodule.span ℝ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ)) := by
  classical
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨N,hN,rfl⟩ := hM
    intro z
    have h : realMatrix (z • complexMatrix N) = z.re • N := by
      ext i j
      simp [realMatrix,complexMatrix,Matrix.smul_apply,Complex.mul_re]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hN)
  | zero =>
    intro z
    have h : realMatrix (z • (0 : Matrix (ZMod n) (ZMod n) ℂ)) = 0 := by ext i j; simp [realMatrix]
    rw [h]
    exact Submodule.zero_mem _
  | add M N _ _ hM hN =>
    intro z
    have h : realMatrix (z • (M+N)) = realMatrix (z • M) + realMatrix (z • N) := by
      ext i j
      simp [realMatrix]
      ring
    rw [h]
    exact Submodule.add_mem _ (hM z) (hN z)
  | smul z M _ hM =>
    intro w
    rw [smul_smul]
    exact hM (w*z)

theorem real_in_span_of_complex {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℝ)
    (h : complexMatrix M ∈ Submodule.span ℂ (complexGen : Set (Matrix (ZMod n) (ZMod n) ℂ))) :
    M ∈ Submodule.span ℝ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ)) := by
  have hh := complex_span_real _ h 1
  have he : realMatrix ((1 : ℂ) • complexMatrix M) = M := by ext i j; simp [realMatrix,complexMatrix]
  rw [he] at hh
  exact hh

noncomputable def matrixCoeff {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℂ) (a b : ZMod n) : ℂ :=
  ∑ i : ZMod n, ∑ j : ZMod n, ZMod.stdAddChar (a*i+b*j) * M i j

noncomputable def fourierMode {n : ℕ} [NeZero n] (a b : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ :=
  fun i j => ZMod.stdAddChar (-(a*i+b*j))

theorem char_sum {n : ℕ} [NeZero n] (a : ZMod n) :
    ∑ i : ZMod n, ZMod.stdAddChar (a*i) = if a=0 then (n : ℂ) else 0 := by
  by_cases h : a = 0
  · subst a
    simp [AddChar.map_zero_eq_one]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

theorem fourier_expansion {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℂ) :
    ∑ a : ZMod n, ∑ b : ZMod n, matrixCoeff M a b • fourierMode a b =
      (n : ℂ)^2 • M := by
  classical
  ext u v
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,matrixCoeff,fourierMode,Finset.sum_mul]
  have he (a b i j : ZMod n) :
      ZMod.stdAddChar (a*i+b*j) * M i j * ZMod.stdAddChar (-(a*u+b*v)) =
        (ZMod.stdAddChar (a*(i-u)) * ZMod.stdAddChar (b*(j-v))) * M i j := by
    rw [mul_right_comm,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [he]
  let f (a b i j : ZMod n) := ZMod.stdAddChar (a*(i-u)) * ZMod.stdAddChar (b*(j-v)) * M i j
  change (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = _
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = (n : ℂ)^2 * M u v := by
      dsimp [f]
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      have hsum (k : ZMod n) : ∑ a : ZMod n, ZMod.stdAddChar (a*k) = if k=0 then (n:ℂ) else 0 := by
        simpa only [mul_comm] using char_sum k
      simp only [hsum,sub_eq_zero]
      simp
      exact Or.inl (sq _).symm

theorem coeff_forbidden_zero {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℝ)
    (hM : IsPanmagic M) (a b : ZMod n)
    (hnz : a ≠ 0 ∨ b ≠ 0)
    (hbad : a=0 ∨ b=0 ∨ a=b ∨ a=-b) :
    matrixCoeff (complexMatrix M) a b = 0 := by
  classical
  obtain ⟨s,hr,hc,hd,ha⟩ := hM
  have hr' (i : ZMod n) : ∑ j, complexMatrix M i j = (s : ℂ) := by
    unfold complexMatrix
    exact_mod_cast hr i
  have hc' (j : ZMod n) : ∑ i, complexMatrix M i j = (s : ℂ) := by
    unfold complexMatrix
    exact_mod_cast hc j
  have hd' (k : ZMod n) : ∑ i, complexMatrix M i (i-k) = (s : ℂ) := by
    unfold complexMatrix
    exact_mod_cast hd k
  have ha' (k : ZMod n) : ∑ i, complexMatrix M i (k-i) = (s : ℂ) := by
    unfold complexMatrix
    exact_mod_cast ha k
  rcases hbad with rfl|rfl|rfl|he
  · have hb : b ≠ 0 := by tauto
    unfold matrixCoeff
    simp only [zero_mul,zero_add]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hc']
    rw [← Finset.sum_mul,char_sum,ite_eq_right hb,zero_mul]
  · have hb : a ≠ 0 := by tauto
    unfold matrixCoeff
    simp only [zero_mul,add_zero]
    simp_rw [← Finset.mul_sum,hr']
    rw [← Finset.sum_mul,char_sum,ite_eq_right hb,zero_mul]
  · have hb : a ≠ 0 := by tauto
    unfold matrixCoeff
    have hh (i : ZMod n) : (∑ j, ZMod.stdAddChar (a*i+a*j) * complexMatrix M i j) =
        ∑ k, ZMod.stdAddChar (a*k) * complexMatrix M i (k-i) := by
      apply Fintype.sum_equiv (Equiv.addLeft i)
      intro j
      change ZMod.stdAddChar (a*i+a*j) * complexMatrix M i j =
        ZMod.stdAddChar (a*(i+j)) * complexMatrix M i (i+j-i)
      rw [show i+j-i=j by ring,mul_add]
    simp_rw [hh]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,ha']
    rw [← Finset.sum_mul,char_sum,ite_eq_right hb,zero_mul]
  · have hb : a ≠ 0 := by
      intro h
      have hb' : b=0 := by linear_combination he + -h
      exact hnz.elim (fun h' => h' h) (fun h' => h' hb')
    have hb' : b = -a := by linear_combination he
    rw [hb']
    unfold matrixCoeff
    have hh (i : ZMod n) : (∑ j, ZMod.stdAddChar (a*i+(-a)*j) * complexMatrix M i j) =
        ∑ k, ZMod.stdAddChar (a*k) * complexMatrix M i (i-k) := by
      apply Fintype.sum_equiv ((Equiv.neg _).trans (Equiv.addLeft i))
      intro j
      change ZMod.stdAddChar (a*i+(-a)*j) * complexMatrix M i j =
        ZMod.stdAddChar (a*(i + -j)) * complexMatrix M i (i-(i + -j))
      rw [show i-(i + -j)=j by ring]
      congr 2
      ring
    simp_rw [hh]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hd']
    rw [← Finset.sum_mul,char_sum,ite_eq_right hb,zero_mul]

noncomputable def translateMatrix {n : ℕ} [NeZero n] {R : Type*} (M : Matrix (ZMod n) (ZMod n) R)
    (s t : ZMod n) : Matrix (ZMod n) (ZMod n) R :=
  fun i j => M (i+s) (j+t)

theorem translate_panmagic {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℝ)
    (hM : IsPanmagic M) (s t : ZMod n) : IsPanmagic (translateMatrix M s t) := by
  obtain ⟨c,hr,hc,hd,ha⟩ := hM
  refine ⟨c,?_,?_,?_,?_⟩
  · intro i
    rw [← hr (i+s)]
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun j => rfl)
  · intro j
    rw [← hc (j+t)]
    exact Fintype.sum_equiv (Equiv.addRight s) _ _ (fun i => rfl)
  · intro k
    rw [← hd (k+s-t)]
    apply Fintype.sum_equiv (Equiv.addRight s)
    intro i
    change M (i+s) ((i-k)+t) = M (i+s) ((i+s)-(k+s-t))
    congr 1
    ring
  · intro k
    rw [← ha (k+s+t)]
    apply Fintype.sum_equiv (Equiv.addRight s)
    intro i
    change M (i+s) ((k-i)+t) = M (i+s) ((k+s+t)-(i+s))
    congr 1
    ring

theorem translate_generator {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℝ)
    (hM : M ∈ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ))) (s t : ZMod n) :
    translateMatrix M s t ∈ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ)) := by
  classical
  obtain ⟨σ,hσ,hpan⟩ := hM
  let τ : Equiv.Perm (ZMod n) := (Equiv.addRight t).trans (σ.trans (Equiv.addRight (-s)))
  refine ⟨τ,?_,translate_panmagic M hpan s t⟩
  rw [hσ]
  ext i j
  simp [translateMatrix,Equiv.Perm.permMatrix,τ,eq_comm]
  congr 1
  apply propext
  constructor <;> intro h <;> linear_combination h

theorem translation_projection {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℂ) (a b : ZMod n) :
    (∑ s : ZMod n, ∑ t : ZMod n, ZMod.stdAddChar (a*s+b*t) • translateMatrix M s t) =
      matrixCoeff M a b • fourierMode a b := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,translateMatrix,matrixCoeff,fourierMode,
    Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.addLeft i)
  intro s
  apply Fintype.sum_equiv (Equiv.addLeft j)
  intro t
  change ZMod.stdAddChar (a*s+b*t) * M (i+s) (j+t) =
    ZMod.stdAddChar (a*(i+s)+b*(j+t)) * M (i+s) (j+t) * ZMod.stdAddChar (-(a*i+b*j))
  rw [mul_right_comm,← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem mode_of_nonzero_coeff {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℝ)
    (hM : M ∈ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ))) (a b : ZMod n)
    (h : matrixCoeff (complexMatrix M) a b ≠ 0) :
    fourierMode a b ∈ Submodule.span ℂ (complexGen : Set (Matrix (ZMod n) (ZMod n) ℂ)) := by
  let S := Submodule.span ℂ (complexGen : Set (Matrix (ZMod n) (ZMod n) ℂ))
  have hsum : (∑ s : ZMod n, ∑ t : ZMod n, ZMod.stdAddChar (a*s+b*t) • translateMatrix (complexMatrix M) s t) ∈ S := by
    apply Submodule.sum_mem
    intro s _
    apply Submodule.sum_mem
    intro t _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨translateMatrix M s t, translate_generator M hM s t,rfl⟩
  rw [translation_projection] at hsum
  have hh := S.smul_mem (matrixCoeff (complexMatrix M) a b)⁻¹ hsum
  rwa [smul_smul,inv_mul_cancel₀ h,one_smul] at hh

theorem panmagic_span_of_fourier {n : ℕ} [NeZero n]
    (h : ∀ a b : ZMod n, (a=0 ∧ b=0) ∨ (a≠0 ∧ b≠0 ∧ a≠b ∧ a≠-b) →
      ∃ P ∈ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ)),
        matrixCoeff (complexMatrix P) a b ≠ 0) (M : Matrix (ZMod n) (ZMod n) ℝ)
    (hM : IsPanmagic M) :
    M ∈ Submodule.span ℝ (PanmagicGenerators : Set (Matrix (ZMod n) (ZMod n) ℝ)) := by
  classical
  let S := Submodule.span ℂ (complexGen : Set (Matrix (ZMod n) (ZMod n) ℂ))
  have hv (a b : ZMod n) : matrixCoeff (complexMatrix M) a b • fourierMode a b ∈ S := by
    by_cases hg : (a=0 ∧ b=0) ∨ (a≠0 ∧ b≠0 ∧ a≠b ∧ a≠-b)
    · obtain ⟨P,hP,hcoeff⟩ := h a b hg
      exact S.smul_mem _ (mode_of_nonzero_coeff P hP a b hcoeff)
    · have hnz : a ≠ 0 ∨ b ≠ 0 := by tauto
      have hbad : a=0 ∨ b=0 ∨ a=b ∨ a=-b := by tauto
      rw [coeff_forbidden_zero M hM a b hnz hbad,zero_smul]
      exact S.zero_mem
  have hh : (∑ a : ZMod n, ∑ b : ZMod n, matrixCoeff (complexMatrix M) a b • fourierMode a b) ∈ S := by
    exact Submodule.sum_mem S (fun a _ => Submodule.sum_mem S (fun b _ => hv a b))
  rw [fourier_expansion] at hh
  have hn : (n : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne n)
  have hM' := S.smul_mem ((n : ℂ)^2)⁻¹ hh
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at hM'
  exact real_in_span_of_complex M hM'
