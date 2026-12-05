import Theorems.MaxwellTheorem.A
import Theorems.MaxwellTheorem.Equiv
import Theorems.MaxwellTheorem.Analysis

/-!
# Maxwell's theorem: proof of statement A

Characteristic-function proof. With `Φ(t) = E exp(i t·X)`:
* independence gives `Φ(t) = ∏ φⱼ(tⱼ)`;
* invariance under orthogonal `G` gives `Φ(t G) = Φ(t)`, and a Householder reflection shows
  `Φ u = Φ w` whenever `|u| = |w|`;
* hence all `φⱼ` agree with one even `ψ` with `ψ a * ψ b = ψ √(a²+b²)`, which is a centred
  Gaussian by `gauss_of_mul`; uniqueness of characteristic functions finishes.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal Matrix

namespace TuriMath.MaxwellTheorem

/-- Householder reflection: equal-norm vectors are related by an orthogonal matrix. -/
lemma exists_orth {n : ℕ} (u w : Fin n → ℝ) (h : u ⬝ᵥ u = w ⬝ᵥ w) :
    ∃ G ∈ Matrix.orthogonalGroup (Fin n) ℝ, u ᵥ* G = w := by
  by_cases hd : u - w = 0
  · exact ⟨1, one_mem _, by rw [Matrix.vecMul_one]; exact sub_eq_zero.mp hd⟩
  set d := u - w with hdd
  have hdd0 : d ⬝ᵥ d ≠ 0 := fun h0 => hd (dotProduct_self_eq_zero.mp h0)
  have hud : 2 * (u ⬝ᵥ d) = d ⬝ᵥ d := by
    simp only [hdd, dotProduct_sub, sub_dotProduct, dotProduct_comm w u]; linarith
  set c : ℝ := 2 / (d ⬝ᵥ d) with hc
  set V : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec d d with hV
  refine ⟨1 - c • V, ?_, ?_⟩
  · rw [mem_orth_iff]
    have hVt : Vᵀ = V := by
      rw [hV, Matrix.transpose_vecMulVec]
    have hVV : V * V = (d ⬝ᵥ d) • V := by
      rw [hV, Matrix.vecMulVec_mul_vecMulVec]
      ext i j; simp [Matrix.vecMulVec_apply]; ring
    have hcc : c * (d ⬝ᵥ d) = 2 := by rw [hc]; field_simp
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hVt]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hVV, smul_smul]
    rw [hcc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    ring
  · rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, hV, Matrix.vecMul_vecMulVec]
    have : c * (u ⬝ᵥ d) = 1 := by rw [hc]; field_simp; linarith
    rw [smul_smul, this, one_smul]; simp [hdd]


/-- The characteristic function of the random vector, `t ↦ E exp(i t·X)`. -/
noncomputable def Phi {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (t : Fin n → ℝ) : ℂ :=
  ∫ ω, cexp ((t ⬝ᵥ (fun i => X i ω) : ℝ) * I) ∂P

/-- Marginal characteristic function. -/
noncomputable def phi {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (j : Fin n) (s : ℝ) : ℂ :=
  ∫ ω, cexp ((s : ℂ) * X j ω * I) ∂P

lemma Phi_prod {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (t : Fin n → ℝ) : Phi P X t = ∏ j, phi P X j (t j) := by
  unfold Phi phi
  have hind' := hind.comp (fun j (x : ℝ) => cexp ((t j : ℂ) * x * I))
    (fun j => by fun_prop)
  have hmeas : ∀ j, AEStronglyMeasurable
      ((fun x : ℝ => cexp ((t j : ℂ) * x * I)) ∘ X j) P := by
    intro j
    have := hm j
    exact (by fun_prop : Measurable ((fun x : ℝ => cexp ((t j : ℂ) * x * I)) ∘ X j)).aestronglyMeasurable
  have key := hind'.integral_fun_prod_eq_prod_integral hmeas
  simp only [Function.comp_apply] at key
  rw [← key]
  congr 1; ext ω
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.exp_sum]

lemma Phi_invariant {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hrot : ∀ G ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      P.map (fun ω => G *ᵥ (fun i => X i ω)) = P.map (fun ω i => X i ω))
    (u w : Fin n → ℝ) (h : u ⬝ᵥ u = w ⬝ᵥ w) : Phi P X u = Phi P X w := by
  obtain ⟨G, hG, hGu⟩ := exists_orth u w h
  have hF : ∀ t : Fin n → ℝ, Continuous fun x : Fin n → ℝ => cexp ((t ⬝ᵥ x : ℝ) * I) := by
    intro t
    simp only [dotProduct]
    fun_prop
  have e1 : ∀ t : Fin n → ℝ, Phi P X t =
      ∫ x, cexp ((t ⬝ᵥ x : ℝ) * I) ∂(P.map (fun ω i => X i ω)) := by
    intro t
    rw [integral_map (meas_vec X hm).aemeasurable (hF t).aestronglyMeasurable]; rfl
  have e2 : ∀ t : Fin n → ℝ, Phi P X (t ᵥ* G) =
      ∫ x, cexp ((t ⬝ᵥ x : ℝ) * I) ∂(P.map (fun ω => G *ᵥ (fun i => X i ω))) := by
    intro t
    rw [integral_map (meas_mulVec X hm G).aemeasurable (hF t).aestronglyMeasurable]
    unfold Phi
    simp only [Matrix.dotProduct_mulVec]
  rw [← hGu, e2, hrot G hG, e1]

lemma phi_zero {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (j : Fin n) : phi P X j 0 = 1 := by
  simp [phi]

lemma phi_eq_charFun {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (j : Fin n) (s : ℝ) :
    phi P X j s = charFun (P.map (X j)) s := by
  rw [charFun_apply_real, integral_map (hm j).aemeasurable (by fun_prop)]
  rfl


/-- **Maxwell's theorem** (statement A). -/
theorem main : A.Statement := by
  intro n hn Ω _ P _ X hm hind hrot
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let i0 : Fin n := ⟨0, hn0⟩
  let i1 : Fin n := ⟨1, hn1⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hPhi := Phi_prod P X hm hind
  have hnorm := Phi_invariant P X hm hrot
  -- Φ on a single coordinate
  have hsingle : ∀ j s, Phi P X (Pi.single j s) = phi P X j s := by
    intro j s
    rw [hPhi, Finset.prod_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk, phi_zero]
    · simp
  have hdot : ∀ j (s : ℝ), (Pi.single j s : Fin n → ℝ) ⬝ᵥ Pi.single j s = s ^ 2 := by
    intro j s; simp [dotProduct_single, Pi.single_apply]; ring
  -- all marginals agree with the first
  have hsame : ∀ j s, phi P X j s = phi P X i0 s := by
    intro j s
    rw [← hsingle, ← hsingle]
    exact hnorm _ _ (by rw [hdot, hdot])
  have heven : ∀ s, phi P X i0 (-s) = phi P X i0 s := by
    intro s
    rw [← hsingle, ← hsingle]
    exact hnorm _ _ (by rw [hdot, hdot]; ring)
  have hmul : ∀ a b, phi P X i0 a * phi P X i0 b = phi P X i0 (√(a ^ 2 + b ^ 2)) := by
    intro a b
    have h1 : Phi P X (Pi.single i0 a + Pi.single i1 b) = phi P X i0 a * phi P X i1 b := by
      rw [hPhi, Finset.prod_eq_mul i0 i1 h01]
      · simp [Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2, phi_zero]
      · simp
      · simp
    have h2 : Phi P X (Pi.single i0 a + Pi.single i1 b) = phi P X i0 (√(a ^ 2 + b ^ 2)) := by
      rw [← hsingle]
      apply hnorm
      rw [hdot, Real.sq_sqrt (by positivity)]
      simp [add_dotProduct, dotProduct_add, dotProduct_single, Pi.single_apply, h01, h01.symm]
      ring
    rw [← h2, h1, hsame i1 b]
  -- ψ is a characteristic function
  set μ := P.map (X i0) with hμ
  have hψ : ∀ s, phi P X i0 s = charFun μ s := phi_eq_charFun P X hm i0
  have hcont : Continuous fun s : ℝ => (charFun μ s).re :=
    Complex.continuous_re.comp continuous_charFun
  have hreal : ∀ s, charFun μ s = ((charFun μ s).re : ℂ) := by
    intro s
    have h1 : charFun μ (-s) = (starRingEnd ℂ) (charFun μ s) := charFun_neg s
    have h2 : charFun μ (-s) = charFun μ s := by rw [← hψ, ← hψ, heven]
    rw [h2] at h1
    exact (Complex.conj_eq_iff_re.mp h1.symm).symm
  obtain ⟨c, hc0, hc⟩ := gauss_of_mul (fun s => (charFun μ s).re) hcont
    (by simp [← hψ, phi_zero])
    (fun a => by rw [show charFun μ (-a) = charFun μ a by rw [← hψ, ← hψ, heven]])
    (fun a => (Complex.re_le_norm _).trans (norm_charFun_le_one a))
    (fun a b => by
      have := hmul a b
      rw [hψ, hψ, hψ] at this
      rw [hreal a, hreal b, hreal (√(a ^ 2 + b ^ 2))] at this
      exact_mod_cast this)
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = 2 * c := ⟨⟨2 * c, by positivity⟩, rfl⟩
  refine ⟨v, fun i => ?_⟩
  have hfin : IsFiniteMeasure (gaussianReal 0 v) := inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← phi_eq_charFun P X hm i, hsame, hψ, charFun_gaussianReal, hreal t, hc t, hv]
  push_cast
  congr 1
  ring

end TuriMath.MaxwellTheorem
