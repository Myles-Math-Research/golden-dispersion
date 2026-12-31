import Golden.Proof

/-! Public verification target. The geometric definitions live in Golden/Statement.lean. -/

noncomputable section
open MeasureTheory
namespace Golden.Verified

theorem power : PowerClaim := Golden.fast_power

theorem two_sided :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * Real.log n / (n : ℝ) ≤ gamma - (n:ℝ)*d n ∧
      gamma - (n:ℝ)*d n ≤ C / Real.sqrt n := by
  obtain ⟨c,hc,n₀,hl⟩ := Reverse.log_gap
  obtain ⟨K,hK,h⟩ := Fast.step
  have hk : 0 < K := by linarith
  have hg := gamma_pos
  refine ⟨c,K * Real.sqrt gamma,hc,by positivity,max n₀ 1,?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  refine ⟨hl n h₁,?_⟩
  rw [mul_div_assoc, ← Real.sqrt_div hg.le]
  exact Sweep.critical_gap hK h h₂

theorem local_support : LocalClaim := Golden.local_classification

/-- The support conclusion for finite-dimensional distributions along any
weakly convergent subsequence. No lattice assumption or simplicity assumption
is made on the limiting samples. -/
theorem random_centre {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → (Pt → ℝ) → ℝ} {P : ℕ → Finset Pt}
    {L : (Pt → ℝ) → ℝ}
    (hP : ∀ j, InSquare (P j))
    (hN : ∀ m : ℕ, ∃ j₀ : ℕ, ∀ j ≥ j₀, m ≤ (P j).card)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j ≥ j₀,
      |((P j).card : ℝ)*disp (P j) - gamma| < ε)
    (hw : Rigid.FiniteWeak P μ X)
    (hX : ∀ f : Pt → ℝ, Test f → Measurable fun w => X w f)
    (hs : Rigid.TestSupport μ X L) : GoldenLawSupport L :=
  Rigid.classify_weak local_support hP hN ha hw hX hs

end Golden.Verified

#print Golden.PowerClaim
#print Golden.LocalClaim
#check Golden.Verified.two_sided
#check Golden.Verified.random_centre
#check Golden.root_gap
#check Golden.Reverse.lower
#check Golden.Fast.global_budget
#check Golden.Sweep.band_control
#print axioms Golden.Verified.power
#print axioms Golden.Verified.two_sided
#print axioms Golden.Verified.local_support
#print axioms Golden.Verified.random_centre
#print axioms Golden.root_gap
#print axioms Golden.Fast.global_budget
#print axioms Golden.Sweep.band_control
#print axioms Golden.Reverse.lower
#print axioms Golden.Rigid.Approximable.golden
#print axioms Golden.Fast.symmetric
#print axioms Golden.Fast.off_axis

namespace Golden.Audit

def WeakRate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    0 ≤ gamma - (N : ℝ) * d N ∧ gamma - (N : ℝ) * d N ≤ C

def GenericOnly : Prop :=
  ∀ P : ℕ → Finset Pt, (∀ j, Generic (P j)) →
    (∀ m : ℕ, ∃ j₀ : ℕ, ∀ j ≥ j₀, m ≤ (P j).card) →
    (∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j ≥ j₀,
      |((P j).card : ℝ) * disp (P j) - gamma| < ε) →
    ∀ L : (Pt → ℝ) → ℝ, LocalSupport P L → GoldenLawSupport L

/- These assignment checks must reject weaker statements. The examples
   are isolated tests and none is an input to a verified theorem. -/
example (_weak : WeakRate) : True := by
  fail_if_success
    have : PowerClaim := _weak
  trivial

example (_weak : GenericOnly) : True := by
  fail_if_success
    have : LocalClaim := _weak
  trivial

open Sweep

example (_weak : ∀ {P : Finset Pt} {s : ℝ}, Generic P → 0 < s →
    (active P s).card ≤ 4 * P.card) : True := by
  fail_if_success
    have : ∀ {P : Finset Pt} {s : ℝ}, Generic P → 0 < s →
        (active P s).card ≤ 3 * P.card := _weak
  have : ∀ {P : Finset Pt} {s : ℝ}, Generic P → 0 < s →
      (active P s).card ≤ 3 * P.card := @card_active_le
  trivial

example (_weak : ∀ {P : Finset Pt} {s : ℝ}, Generic P → 0 < s → 2 * disp P ≤ s →
    s ≤ 1 → (1 - s) * (1 - 3 * disp P / s) ≤ ∑ e ∈ edges P, w e * T P e s) : True := by
  fail_if_success
    have : ∀ {P : Finset Pt} {s : ℝ}, Generic P → 0 < s → 2 * disp P ≤ s →
      s ≤ 1 → (1 - s) * (1 - 2 * disp P / s) ≤ ∑ e ∈ edges P, w e * T P e s := _weak
  have : ∀ {P : Finset Pt} {s : ℝ}, Generic P → 0 < s → 2 * disp P ≤ s →
      s ≤ 1 → (1 - s) * (1 - 2 * disp P / s) ≤ ∑ e ∈ edges P, w e * T P e s := @sum_wT_ge
  trivial

/-- Both points lie on the boundary. The whole open square is empty.
The finite definition allows both identical abscissae and boundary points. -/
theorem tied_boundary :
    ∃ P : Finset Pt, InSquare P ∧ P.card = 2 ∧ ¬ Generic P ∧ disp P = 1 := by
  let P : Finset Pt := {(0,0),(0,1)}
  refine ⟨P, ?_, ?_, ?_, le_antisymm (disp_le_one P) ?_⟩
  · intro z hz
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num
  · simp [P]
  · intro hg
    exact lt_irrefl (0 : ℝ) (hg.1 (0,0) (by simp [P])).1
  · have hv : Vacant P 0 1 0 1 := by
      intro z hz h _ _ _
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact (lt_irrefl _ h)
    simpa using area_le_disp (le_refl 0) zero_lt_one (le_refl 1)
      (le_refl 0) zero_lt_one (le_refl 1) hv

theorem excludes_upper_endpoint (P : Finset Pt) (e : Edge) :
    T P e (H P e) = 0 ∧ e ∉ active P (H P e) := by
  constructor
  · exact T_zero (by simp)
  · simp [active]

example {P : Finset Pt} {_a : ℝ}
    (_weak : ∀ s : ℝ, 0 < s → (∑ e ∈ edges P, T P e s / s) ≤ (P.card:ℝ)) : True := by
  fail_if_success
    have : DeficitBound P _a := _weak
  trivial

/-- The lower endpoint is excluded, the upper endpoint included.
The cover itself only needs interior points. -/
theorem counted_row :
    (0 : ℤ) ∉ Reverse.row 1 0 0 ∧ (1 : ℤ) ∈ Reverse.row 1 0 0 := by
  norm_num [Reverse.row_iff, Upper.X]

example (_weak : ∀ {N m n : ℕ} {u a : ℝ}, 16 ≤ m → 0 < n → 3/2 ≤ u → u ≤ 8/5 →
    (n:ℝ)*u = (N:ℝ)+(m:ℝ)/8 → Reverse.L n u a < (N:ℝ)+(m:ℝ)/8-(m:ℝ)/4+2 →
    d N ≤ gamma / ((N:ℝ)+1)) : True := by
  fail_if_success
    have : ∀ {N m n : ℕ} {u a : ℝ}, 16 ≤ m → 0 < n → 3/2 ≤ u → u ≤ 8/5 →
        (n:ℝ)*u = (N:ℝ)+(m:ℝ)/8 → Reverse.L n u a < (N:ℝ)+(m:ℝ)/8-(m:ℝ)/4+2 →
        d N ≤ gamma / ((N:ℝ)+(m:ℝ)/8) := _weak
  have : ∀ {N m n : ℕ} {u a : ℝ}, 16 ≤ m → 0 < n → 3/2 ≤ u → u ≤ 8/5 →
      (n:ℝ)*u = (N:ℝ)+(m:ℝ)/8 → Reverse.L n u a < (N:ℝ)+(m:ℝ)/8-(m:ℝ)/4+2 →
      d N ≤ gamma / ((N:ℝ)+(m:ℝ)/8) := @Reverse.d_upper_of_count
  trivial

/-- This witness rules out the unsigned budget for the critical weights. -/
theorem negative_at_log100 : Fast.A (Real.log 100) < 0 := by
  have hx : (0:ℝ) < 100 := by norm_num
  have he := Fast.A_rat (Real.log 100)
  rw [Real.exp_log hx] at he
  have hn : Fast.na 100 < 0 := by
    unfold Fast.na
    ring_nf
    linarith [phi_pos]
  have h : (phi+2)*Fast.A (Real.log 100)*Fast.da 100 < 0 :=
    he.trans_lt (mul_neg_of_pos_of_neg (by norm_num) hn)
  have hp : 0 < phi + 2 := by linarith [phi_pos]
  exact neg_of_mul_neg_right (neg_of_mul_neg_left h (Fast.da_pos hx).le) hp.le

end Golden.Audit

#print axioms Golden.Audit.negative_at_log100
#print axioms Golden.Audit.counted_row
#print axioms Golden.Audit.tied_boundary
#print axioms Golden.Audit.excludes_upper_endpoint
