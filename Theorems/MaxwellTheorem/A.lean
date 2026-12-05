import Mathlib

/-!
# Maxwell's theorem (Herschel–Maxwell), statement A

Formalizer A (Noether). Source: Wikipedia, "Maxwell's theorem", lead and section
*Equivalent statements*; Bryc 1995 p. 1; Feller vol. II p. 187; Maxwell 1860, Prop. IV.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace TuriMath.MaxwellTheorem.A

/-- **Maxwell's theorem.**

Mapping from the source quote (*Equivalent statements* form) to the Lean:
* "a random vector in ℝⁿ" / "vector-valued random variable X = (X₁, …, Xₙ)ᵀ" —
  a probability space `(Ω, P)` and `n` real random variables `X : Fin n → Ω → ℝ`, each
  measurable; the vector is `ω ↦ (fun i => X i ω) : Fin n → ℝ`.
* "in ℝⁿ", with `n ≥ 2` — `2 ≤ n` (classical hypothesis, issue note: for `n = 1` any
  symmetric law is invariant under `±1`, so the theorem is false there).
* "the components are independent" — `iIndepFun X P` (mutual independence).
* "the distribution of X is the same as the distribution of GX for every n×n orthogonal
  matrix G" — for every `G ∈ Matrix.orthogonalGroup (Fin n) ℝ`, the pushforward of `P`
  under `ω ↦ G *ᵥ X(ω)` equals the pushforward under `ω ↦ X(ω)`.
* "the components are normally distributed with expected value 0 and all have the same
  variance" — one `v : ℝ≥0` with `P.map (X i) = gaussianReal 0 v` for every `i`.
  `v = 0` is allowed (`gaussianReal 0 0 = dirac 0`, the degenerate normal law; issue note).
  "Identically distributed" (lead) follows since all laws equal the same `gaussianReal 0 v`.

Choices: `Ω : Type` (universe 0) — any probability space; `ℝ` not `ℝ≥0` for components;
law equality via `Measure.map` rather than `IdentDistrib` (same content, measurable maps). -/
def Statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) →
    iIndepFun X P →
    (∀ G ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      P.map (fun ω => G *ᵥ (fun i => X i ω)) = P.map (fun ω i => X i ω)) →
    ∃ v : ℝ≥0, ∀ i, P.map (X i) = gaussianReal 0 v

/-! ## Sanity section

The hypotheses can hold together: `n = 2`, `Ω = Unit` with the Dirac probability, and
`X = 0`. Measurable, independent (a Dirac law makes every family independent), and
invariant because `G *ᵥ 0 = 0`. -/

example : ∃ (n : ℕ) (_ : 2 ≤ n) (X : Fin n → Unit → ℝ),
    (∀ i, Measurable (X i)) ∧
    iIndepFun X (Measure.dirac ()) ∧
    (∀ G ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (Measure.dirac ()).map (fun ω => G *ᵥ (fun i => X i ω)) =
        (Measure.dirac ()).map (fun ω i => X i ω)) := by
  refine ⟨2, le_rfl, fun _ _ => 0, fun _ => measurable_const, ?_, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h : ∀ i ∈ S, (0 : ℝ) ∈ sets i
    · have hS : (⋂ i ∈ S, (fun _ : Unit => (0 : ℝ)) ⁻¹' sets i) = Set.univ := by
        ext u; simpa using h
      rw [hS, measure_univ, Finset.prod_eq_one]
      intro i hi
      have : (fun _ : Unit => (0 : ℝ)) ⁻¹' sets i = Set.univ := by
        ext u; simpa using h i hi
      rw [this, measure_univ]
    · push Not at h
      obtain ⟨i, hi, hni⟩ := h
      have h0 : (fun _ : Unit => (0 : ℝ)) ⁻¹' sets i = ∅ := by
        ext u; simpa using hni
      have hS : (⋂ j ∈ S, (fun _ : Unit => (0 : ℝ)) ⁻¹' sets j) = ∅ :=
        Set.eq_empty_of_subset_empty (h0 ▸ Set.biInter_subset_of_mem hi)
      rw [hS, measure_empty]
      symm
      exact Finset.prod_eq_zero hi (by rw [h0, measure_empty])
  · intro G _
    simp only [Measure.map_const, measure_univ, one_smul]
    rw [show (fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero]

end TuriMath.MaxwellTheorem.A
