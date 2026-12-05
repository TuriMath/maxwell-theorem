import Theorems.MaxwellTheorem.A
import Theorems.MaxwellTheorem.B

/-!
# Maxwell's theorem: A ↔ B

Each direction takes the other statement as hypothesis and translates the three hypotheses
(independence, orthogonality, invariance) between the `Mathlib` phrasing of A and the
elementary phrasing of B. The conclusions are syntactically the same.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace TuriMath.MaxwellTheorem

/-- `Gᵀ G = 1` iff `G` is in Mathlib's orthogonal group. -/
lemma mem_orth_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    G ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Gᵀ * G = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff']

lemma meas_vec {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) : Measurable (fun ω i => X i ω) :=
  measurable_pi_iff.mpr hX

lemma meas_mulVec {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (G : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun ω => G *ᵥ (fun i => X i ω)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (hX j).const_mul _

/-- Independence in A's form ↔ in B's form. -/
lemma indep_iff {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) :
    iIndepFun X P ↔ B.Independent P X := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  constructor
  · intro h A hA
    simpa using h Finset.univ (sets := A) (fun i _ => hA i)
  · intro h S sets hs
    classical
    have := h (fun i => if i ∈ S then sets i else Set.univ) (fun i => by
      by_cases hi : i ∈ S <;> simp [hi, hs])
    have e1 : (⋂ i, X i ⁻¹' (if i ∈ S then sets i else Set.univ)) =
        ⋂ i ∈ S, X i ⁻¹' sets i := by
      ext x; simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hx i hi; simpa [hi] using hx i
      · intro hx i; by_cases hi : i ∈ S <;> simp [hi, hx]
    rw [e1] at this
    rw [this, ← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · intro i _ hi; simp [hi]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA Ω _ P _ n X hn hmeas hind hrot
    refine hA n hn Ω P X hmeas ((indep_iff P X).mpr hind) ?_
    intro G hG
    rw [mem_orth_iff] at hG
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply (meas_mulVec X hmeas G) hS,
      Measure.map_apply (meas_vec X hmeas) hS]
    exact (hrot G hG S hS).symm
  · intro hB n hn Ω _ P _ X hmeas hind hrot
    refine hB Ω P n X hn hmeas ((indep_iff P X).mp hind) ?_
    intro G hG S hS
    have := hrot G ((mem_orth_iff G).mpr hG)
    have h2 := congrArg (fun m => m S) this
    simp only [Measure.map_apply (meas_mulVec X hmeas G) hS,
      Measure.map_apply (meas_vec X hmeas) hS] at h2
    exact h2.symm

end TuriMath.MaxwellTheorem
