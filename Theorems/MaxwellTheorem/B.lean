import Mathlib

/-!
# Maxwell's theorem (Herschel–Maxwell), statement B

Formalizer B (Gauss), written blind to statement A.

Source (Wikipedia, "Maxwell's theorem", *Equivalent statements*):
> If the probability distribution of a vector-valued random variable X = ( X₁, ..., Xₙ )ᵀ is the
> same as the distribution of GX for every n×n orthogonal matrix G and the components are
> independent, then the components X₁, ..., Xₙ are normally distributed with expected value 0
> and all have the same variance.

This phrasing is deliberately elementary: independence is the product rule for Borel boxes,
"orthogonal" is `Gᵀ G = 1`, and "same distribution" is equality of probabilities of every Borel
set of `ℝⁿ`. Only the conclusion uses Mathlib's `gaussianReal`.

## Source ↦ Lean, one line each
* "a vector-valued random variable X = (X₁, …, Xₙ)ᵀ" ↦ `X : Fin n → Ω → ℝ`, each `X i` measurable,
  on a probability space `(Ω, P)`; the vector at `ω` is `fun i => X i ω`.
* "n" (classical statement, see issue notes: needs n ≥ 2) ↦ `2 ≤ n`.
* "for every n×n orthogonal matrix G" ↦ `∀ G : Matrix (Fin n) (Fin n) ℝ, Gᵀ * G = 1 → …`.
* "the distribution of X is the same as the distribution of GX" ↦ for every measurable
  `S ⊆ (Fin n → ℝ)`, `P {ω | X ω ∈ S} = P {ω | G *ᵥ X ω ∈ S}`.
* "the components are independent" ↦ for all Borel `A₁, …, Aₙ ⊆ ℝ`,
  `P (⋂ i, {Xᵢ ∈ Aᵢ}) = ∏ i, P {Xᵢ ∈ Aᵢ}`.
* "all have the same variance" ↦ one `v : ℝ≥0` (σ² = 0 allowed: the degenerate normal law).
* "normally distributed with expected value 0" ↦ `P.map (X i) = gaussianReal 0 v` for every `i`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace TuriMath.MaxwellTheorem.B

/-- The random vector `(X₁ ω, …, Xₙ ω)`. -/
def vec {Ω : Type} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : Fin n → ℝ := fun i => X i ω

/-- Components are mutually independent: the product rule on every Borel box. -/
def Independent {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) : Prop :=
  ∀ A : Fin n → Set ℝ, (∀ i, MeasurableSet (A i)) →
    P (⋂ i, X i ⁻¹' A i) = ∏ i, P (X i ⁻¹' A i)

/-- The law of `X` equals the law of `G X` for every orthogonal `G` (`Gᵀ G = 1`). -/
def RotationInvariant {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) : Prop :=
  ∀ G : Matrix (Fin n) (Fin n) ℝ, Gᵀ * G = 1 →
    ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      P {ω | vec X ω ∈ S} = P {ω | G *ᵥ vec X ω ∈ S}

/-- **Maxwell's theorem.** For `n ≥ 2`, a random vector in `ℝⁿ` with independent components whose
law is invariant under every orthogonal matrix has all components `N(0, v)` for one `v ≥ 0`. -/
def Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ),
    2 ≤ n →
    (∀ i, Measurable (X i)) →
    Independent P X →
    RotationInvariant P X →
    ∃ v : ℝ≥0, ∀ i, P.map (X i) = gaussianReal 0 v

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- The zero vector in `ℝ²` on a one-point space satisfies every hypothesis. -/
example :
    (2 ≤ 2) ∧
    (∀ i, Measurable (((fun _ _ => (0 : ℝ)) : Fin 2 → Unit → ℝ) i)) ∧
    Independent (Measure.dirac ()) ((fun _ _ => (0 : ℝ)) : Fin 2 → Unit → ℝ) ∧
    RotationInvariant (Measure.dirac ()) ((fun _ _ => (0 : ℝ)) : Fin 2 → Unit → ℝ) := by
  refine ⟨le_rfl, fun _ => measurable_const, ?_, ?_⟩
  · intro A _
    classical
    by_cases h : ∀ i, (0 : ℝ) ∈ A i
    · have hu : ∀ i, ((fun _ _ => (0 : ℝ)) : Fin 2 → Unit → ℝ) i ⁻¹' A i = Set.univ :=
        fun i => Set.eq_univ_of_forall (fun _ => h i)
      simp only [hu, Set.iInter_univ, measure_univ, Finset.prod_const_one]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      have he : ((fun _ _ => (0 : ℝ)) : Fin 2 → Unit → ℝ) j ⁻¹' A j = ∅ :=
        Set.eq_empty_of_forall_notMem (fun _ hx => hj hx)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [he, measure_empty])]
      exact measure_mono_null (Set.iInter_subset _ j) (by rw [he, measure_empty])
  · intro G _ S _
    have : vec ((fun _ _ => (0 : ℝ)) : Fin 2 → Unit → ℝ) = fun _ => 0 := rfl
    simp [this, Matrix.mulVec_zero]

/-- …and the conclusion holds for it with `v = 0` (degenerate normal law `N(0,0) = δ₀`). -/
example : ∃ v : ℝ≥0, ∀ i : Fin 2,
    (Measure.dirac ()).map (((fun _ _ => (0 : ℝ)) : Fin 2 → Unit → ℝ) i) = gaussianReal 0 v :=
  ⟨0, fun _ => by simp [gaussianReal_zero_var]⟩

/-! ## Concrete checks -/

/-- Rotation by 90° in ℝ²: `G = [[0,-1],[1,0]]` has `Gᵀ G = 1`, so it is one of the `G`. -/
example : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, -1; 1, 0] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A reflection with shear is *not* orthogonal: `[[1,1],[0,1]]ᵀ [[1,1],[0,1]] ≠ 1`. -/
example : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 1; 0, 1] ≠ 1 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- Why `n ≥ 2`: for `n = 1` the only orthogonal matrices are `±1`
(`g² = 1`), so any symmetric law (e.g. a fair ±1 coin) would be invariant without being normal. -/
example (G : Matrix (Fin 1) (Fin 1) ℝ) (h : Gᵀ * G = 1) : G 0 0 = 1 ∨ G 0 0 = -1 := by
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply] at this
  have h2 : (G 0 0 - 1) * (G 0 0 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; linarith
  · right; linarith

end TuriMath.MaxwellTheorem.B
