import Mathlib

/-!
# Analytic lemmas for Maxwell's theorem

A continuous function with `ρ a * ρ b = ρ (√(a²+b²))` is a Gaussian `exp (-c a²)`.
-/

open Filter Topology

namespace TuriMath.MaxwellTheorem

/-- A continuous function additive on `[0,∞)` is linear there. -/
lemma linear_of_add (h : ℝ → ℝ) (hc : Continuous h)
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → h (x + y) = h x + h y) :
    ∀ x, 0 ≤ x → h x = x * h 1 := by
  have h0 : h 0 = 0 := by
    have := hadd 0 0 le_rfl le_rfl
    simp at this; linarith
  let H : ℝ →+ ℝ :=
    { toFun := fun x => h (max x 0) - h (max (-x) 0)
      map_zero' := by simp [h0]
      map_add' := by
        intro x y
        rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
          rcases le_total 0 (x + y) with hxy | hxy
        · simp only [max_eq_left hx, max_eq_left hy, max_eq_left hxy,
            max_eq_right (neg_nonpos.mpr hx), max_eq_right (neg_nonpos.mpr hy),
            max_eq_right (neg_nonpos.mpr hxy), h0, hadd x y hx hy]; ring
        · have : x + y = 0 := by linarith
          have hx0 : x = 0 := by linarith
          have hy0 : y = 0 := by linarith
          subst hx0; subst hy0; simp [h0]
        · -- x ≥ 0, y ≤ 0, x+y ≥ 0
          have e := hadd (x + y) (-y) hxy (by linarith)
          simp only [max_eq_left hx, max_eq_right hy, max_eq_left hxy,
            max_eq_right (neg_nonpos.mpr hx), max_eq_left (neg_nonneg.mpr hy),
            max_eq_right (neg_nonpos.mpr hxy), h0, show x + y + -y = x by ring] at e ⊢
          linarith
        · have e := hadd x (-(x + y)) hx (by linarith)
          simp only [max_eq_left hx, max_eq_right hy, max_eq_right hxy,
            max_eq_right (neg_nonpos.mpr hx), max_eq_left (neg_nonneg.mpr hy),
            max_eq_left (neg_nonneg.mpr hxy), h0, show x + -(x + y) = -y by ring] at e ⊢
          simp only [neg_add_rev, max_eq_left (neg_nonneg.mpr hxy)] at *
          linarith
        · have e := hadd (x + y) (-x) hxy (by linarith)
          simp only [max_eq_right hx, max_eq_left hy, max_eq_left hxy,
            max_eq_left (neg_nonneg.mpr hx), max_eq_right (neg_nonpos.mpr hy),
            max_eq_right (neg_nonpos.mpr hxy), h0, show x + y + -x = y by ring] at e ⊢
          linarith
        · have e := hadd y (-(x + y)) hy (by linarith)
          simp only [max_eq_right hx, max_eq_left hy, max_eq_right hxy,
            max_eq_left (neg_nonneg.mpr hx), max_eq_right (neg_nonpos.mpr hy),
            max_eq_left (neg_nonneg.mpr hxy), h0, show y + -(x + y) = -x by ring] at e ⊢
          linarith
        · have : x + y = 0 := by linarith
          have hx0 : x = 0 := by linarith
          have hy0 : y = 0 := by linarith
          subst hx0; subst hy0; simp [h0]
        · simp only [max_eq_right hx, max_eq_right hy, max_eq_right hxy,
            max_eq_left (neg_nonneg.mpr hx), max_eq_left (neg_nonneg.mpr hy),
            h0]
          have := hadd (-y) (-x) (by linarith) (by linarith)
          rw [max_eq_left (neg_nonneg.mpr hxy)]
          rw [show -(x + y) = -y + -x by ring]
          linarith }
  have hHc : Continuous H := by
    show Continuous (fun x => h (max x 0) - h (max (-x) 0))
    fun_prop
  intro x hx
  have := map_real_smul H hHc x (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at this
  have e1 : H x = h x := by
    show h (max x 0) - h (max (-x) 0) = h x
    rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), h0]; ring
  have e2 : H 1 = h 1 := by
    show h (max 1 0) - h (max (-1) 0) = h 1
    simp [h0]
  rw [← e1, this, e2]

/-- A continuous `ρ` with `ρ a * ρ b = ρ √(a²+b²)`, `ρ 0 = 1`, even, bounded by 1,
is `exp (-c a²)` for some `c ≥ 0`. -/
lemma gauss_of_mul (ρ : ℝ → ℝ) (hc : Continuous ρ) (h0 : ρ 0 = 1)
    (hev : ∀ a, ρ (-a) = ρ a) (hle : ∀ a, ρ a ≤ 1)
    (hmul : ∀ a b, ρ a * ρ b = ρ (√(a ^ 2 + b ^ 2))) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ρ a = Real.exp (-(c * a ^ 2)) := by
  set g : ℝ → ℝ := fun x => ρ (√x) with hg
  have gc : Continuous g := hc.comp Real.continuous_sqrt
  have gmul : ∀ x y, 0 ≤ x → 0 ≤ y → g (x + y) = g x * g y := by
    intro x y hx hy
    simp only [hg]
    rw [hmul, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have g0 : g 0 = 1 := by simp [hg, h0]
  have gneg : ∀ x, x < 0 → g x = 1 := by
    intro x hx; simp [hg, Real.sqrt_eq_zero_of_nonpos hx.le, h0]
  have gnn : ∀ x, 0 ≤ g x := by
    intro x
    rcases lt_or_ge x 0 with hx | hx
    · rw [gneg x hx]; norm_num
    · have : g x = g (x / 2) * g (x / 2) := by
        rw [← gmul _ _ (by positivity) (by positivity)]; congr 1; ring
      rw [this]; exact mul_self_nonneg _
  have gpos : ∀ x, 0 < g x := by
    intro x
    refine lt_of_le_of_ne (gnn x) fun hx => ?_
    have hx0 : 0 ≤ x := by
      by_contra hneg; rw [gneg x (not_le.mp hneg)] at hx; norm_num at hx
    have key : ∀ k : ℕ, g (x / 2 ^ k) = 0 := by
      intro k
      induction k with
      | zero => simpa using hx.symm
      | succ k ih =>
        have hy : 0 ≤ x / 2 ^ k := by positivity
        have : g (x / 2 ^ k) = g (x / 2 ^ (k + 1)) * g (x / 2 ^ (k + 1)) := by
          rw [← gmul _ _ (by positivity) (by positivity)]; congr 1; rw [pow_succ]; ring
        rw [ih] at this
        exact mul_self_eq_zero.mp this.symm
    have tend : Tendsto (fun k : ℕ => x / 2 ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have t2 := (gc.tendsto 0).comp tend
    have : (g ∘ fun k : ℕ => x / 2 ^ k) = fun _ => 0 := funext key
    rw [this] at t2
    have := tendsto_nhds_unique t2 tendsto_const_nhds
    rw [g0] at this; norm_num at this
  set h : ℝ → ℝ := fun x => Real.log (g x) with hh
  have hhc : Continuous h := gc.log fun x => (gpos x).ne'
  have hhadd : ∀ x y, 0 ≤ x → 0 ≤ y → h (x + y) = h x + h y := by
    intro x y hx hy
    simp only [hh]; rw [gmul x y hx hy, Real.log_mul (gpos x).ne' (gpos y).ne']
  have lin := linear_of_add h hhc hhadd
  refine ⟨-h 1, ?_, ?_⟩
  · have : h 1 ≤ 0 := by
      simp only [hh]
      apply Real.log_nonpos (gnn 1)
      simp only [hg, Real.sqrt_one]; exact hle 1
    linarith
  · intro a
    have e1 : ρ a = g (a ^ 2) := by
      simp only [hg, Real.sqrt_sq_eq_abs]
      rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, hev]
    have e2 : g (a ^ 2) = Real.exp (h (a ^ 2)) := by
      simp only [hh]; rw [Real.exp_log (gpos _)]
    rw [e1, e2, lin _ (sq_nonneg a)]
    congr 1; ring

end TuriMath.MaxwellTheorem
