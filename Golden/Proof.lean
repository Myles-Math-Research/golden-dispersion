import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Bound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Rify
import Mathlib.Tactic.IntervalCases
import Golden.Statement

/- Golden.Model -/
section PartModel
noncomputable section
namespace Golden

def δ : ℝ := 1 / 100000
def mid : ℝ := phi⁻¹
def ell : ℝ := Real.log phi
def rho : ℝ := (phi⁻¹)^3
def alpha : ℝ := -mid + 6 * ell / (phi + 2)
def beta : ℝ := mid^2 - 2 * ell / (phi + 2)

theorem delta_pos : 0 < δ := by norm_num [δ]

theorem root5_sq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
theorem root5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
theorem root5_bounds : 2.236067 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.236068 := by
  constructor
  · nlinarith [root5_pos, root5_sq]
  · nlinarith [root5_sq, root5_pos]

theorem phi_bounds : 1.618033 < phi ∧ phi < 1.6180341 := by
  unfold phi
  constructor <;> linarith [root5_bounds.1, root5_bounds.2]

theorem phi_pos : 0 < phi := by linarith [phi_bounds.1]
theorem phi_sq : phi^2 = phi + 1 := by
  unfold phi
  nlinarith [root5_sq]

theorem mid_mul_phi : mid * phi = 1 := inv_mul_cancel₀ phi_pos.ne'
theorem mid_eq : mid = phi - 1 := by
  apply mul_right_cancel₀ phi_pos.ne'
  nlinarith [mid_mul_phi, phi_sq]
theorem mid_sq : mid^2 = 1 - mid := by rw [mid_eq]; nlinarith [phi_sq]
theorem mid_pos : 0 < mid := inv_pos.mpr phi_pos
theorem rho_eq : rho = 2*mid - 1 := by
  change mid ^ 3 = _
  rw [pow_succ, mid_sq]
  nlinarith [mid_sq]
theorem rho_pos : 0 < rho := pow_pos mid_pos 3
theorem rho_bounds : 0.236 < rho ∧ rho < 0.237 := by
  rw [rho_eq, mid_eq]
  constructor <;> linarith [phi_bounds.1, phi_bounds.2]
theorem center_eq : (1 + rho)/2 = mid := by rw [rho_eq]; ring
theorem log_mid : Real.log mid = -ell := Real.log_inv _
theorem log_rho : Real.log rho = -3 * ell := by
  change Real.log (mid^3) = _
  rw [Real.log_pow, log_mid]
  push_cast
  ring

theorem alpha_eq : alpha = -mid + 6*ell/(phi+2) := rfl
theorem beta_eq : beta = mid^2 - 2*ell/(phi+2) := rfl
theorem gamma_pos : 0 < gamma := by
  have := root5_pos
  unfold gamma
  positivity
theorem gamma_bounds : 1 < gamma ∧ gamma < 2 := by
  unfold gamma
  have h := root5_pos
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ h]
    linarith [root5_bounds.1]
theorem mass_eq : (alpha + 3 * beta) * gamma = 1 := by
  have e : alpha + 3 * beta = 5 - 2 * Real.sqrt 5 := by
    rw [alpha_eq, beta_eq, mid_sq, mid_eq]
    unfold phi
    have hv : 0 < Real.sqrt 5 := root5_pos
    field_simp
    ring
  rw [e, gamma]
  have h := root5_pos
  field_simp
  nlinarith [root5_sq]
theorem gamma_rho : gamma * rho = 1 / Real.sqrt 5 := by
  rw [rho_eq, mid_eq, phi, gamma]
  have h := root5_pos
  field_simp
  nlinarith [root5_sq]

set_option maxHeartbeats 800000 in
theorem ell_bounds : 0.4811 < ell ∧ ell < 0.4813 := by
  have hlo := Real.exp_bound (x := 0.4811) (n := 7) (by norm_num) (by decide)
  have hhi := Real.exp_bound (x := 0.4813) (n := 7) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos, abs_le] at hlo hhi
  unfold ell
  constructor
  · apply Real.exp_lt_exp.mp
    rw [Real.exp_log phi_pos]
    linarith [phi_bounds.1]
  · apply Real.exp_lt_exp.mp
    rw [Real.exp_log phi_pos]
    linarith [phi_bounds.2]

theorem alpha_bounds : 0.179 < alpha ∧ alpha < 0.181 := by
  rw [alpha_eq, mid_eq]
  have hp : 0 < phi + 2 := by linarith [phi_pos]
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp]
    nlinarith [phi_sq, phi_bounds.2, ell_bounds.1]
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hp]
    nlinarith [phi_sq, phi_bounds.1, ell_bounds.2]
theorem beta_bounds : 0.115 < beta ∧ beta < 0.117 := by
  rw [beta_eq, mid_sq, mid_eq]
  have hp : 0 < phi + 2 := by linarith [phi_pos]
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ hp]
    nlinarith [phi_sq, phi_bounds.2, ell_bounds.2]
  · rw [sub_lt_comm, lt_div_iff₀ hp]
    nlinarith [phi_sq, phi_bounds.1, ell_bounds.1]
end Golden
end
end PartModel

/- Golden.WeightsUnitAxisDefs -/
section PartWeightsUnitAxisDefs
/-! Expanded polynomials for the derivative along the symmetric axis. -/

noncomputable section
namespace Golden.Fast

def dAx (x : ℝ) : ℝ :=
  (6765 + 10946 * phi) +
    (18321 + 29644 * phi) * x +
    (20761 + 33592 * phi) * x ^ 2 +
    (12818 + 20740 * phi) * x ^ 3 +
    (4702 + 7608 * phi) * x ^ 4 +
    (1046 + 1692 * phi) * x ^ 5 +
    (137 + 222 * phi) * x ^ 6 +
    (9 + 16 * phi) * x ^ 7 +
    x ^ 8

def rAx (x : ℝ) : ℝ :=
  (9582 + 15504 * phi) * x ^ 2 +
    (15614 + 25264 * phi) * x ^ 3 +
    (9844 + 15928 * phi) * x ^ 4 +
    (3014 + 4876 * phi) * x ^ 5 +
    (466 + 755 * phi) * x ^ 6 +
    (34 + 57 * phi) * x ^ 7 +
    (2 + 1 * phi) * x ^ 8

def tAx (x : ℝ) : ℝ :=
  (5168 + 8362 * phi) +
    (6676 + 10802 * phi) * x +
    (2775 + 4490 * phi) * x ^ 2 +
    (283 + 458 * phi) * x ^ 3 +
    (-53 + -86 * phi) * x ^ 4 +
    (-8 + -12 * phi) * x ^ 5

def uAx (x : ℝ) : ℝ :=
  (1398 + 2262 * phi) * x +
    (1893 + 3063 * phi) * x ^ 2 +
    (935 + 1513 * phi) * x ^ 3 +
    (193 + 311 * phi) * x ^ 4 +
    (12 + 22 * phi) * x ^ 5

end Golden.Fast
end
end PartWeightsUnitAxisDefs

/- Golden.PolyParts -/
section PartPolyParts
noncomputable section
namespace Golden.Fast

def part1 (x y : ℝ) : ℝ :=
  (-144946902 + -234529014 * phi) * x +
    (123799434 + 200311692 * phi) * y

def part2 (x y : ℝ) : ℝ :=
  (-250609217 + -405494231 * phi) * x^2 +
    (-93667287 + -151556854 * phi) * x * y +
    (258369020 + 418049856 * phi) * y^2

def part3 (x y : ℝ) : ℝ :=
  (-172190093 + -278609423 * phi) * x^3 +
    (-374137208 + -605366719 * phi) * x^2 * y +
    (165187305 + 267278674 * phi) * x * y^2 +
    (224544534 + 363320688 * phi) * y^3

def part4 (x y : ℝ) : ℝ :=
  (-60453947 + -97816541 * phi) * x^4 +
    (-295191922 + -477630563 * phi) * x^3 * y +
    (-161849796 + -261878471 * phi) * x^2 * y^2 +
    (243655381 + 394242688 * phi) * x * y^3 +
    (104673460 + 169365216 * phi) * y^4

def part5 (x y : ℝ) : ℝ :=
  (-11777705 + -19056727 * phi) * x^5 +
    (-105821104 + -171222143 * phi) * x^4 * y +
    (-195092170 + -315665762 * phi) * x^3 * y^2 +
    (28465106 + 46057509 * phi) * x^2 * y^3 +
    (135716243 + 219593494 * phi) * x * y^4 +
    (28062688 + 45406383 * phi) * y^5

def part6 (x y : ℝ) : ℝ :=
  (-1305679 + -2112633 * phi) * x^6 +
    (-19856916 + -32129165 * phi) * x^5 * y +
    (-75221384 + -121710756 * phi) * x^4 * y^2 +
    (-57016848 + -92255198 * phi) * x^3 * y^3 +
    (49868424 + 80688805 * phi) * x^2 * y^4 +
    (39812435 + 64417873 * phi) * x * y^5 +
    (4274828 + 6916817 * phi) * y^6

def part7 (x y : ℝ) : ℝ :=
  (-78219 + -126561 * phi) * x^7 +
    (-2040802 + -3302087 * phi) * x^6 * y +
    (-13666064 + -22112156 * phi) * x^5 * y^2 +
    (-27708350 + -44833052 * phi) * x^4 * y^3 +
    (-2984962 + -4829770 * phi) * x^3 * y^4 +
    (18929700 + 30628898 * phi) * x^2 * y^5 +
    (6399771 + 10355047 * phi) * x * y^6 +
    (336132 + 543873 * phi) * y^7

def part8 (x y : ℝ) : ℝ :=
  (-1974 + -3194 * phi) * x^8 +
    (-111091 + -179749 * phi) * x^7 * y +
    (-1263746 + -2044784 * phi) * x^6 * y^2 +
    (-5044350 + -8161930 * phi) * x^5 * y^3 +
    (-5411560 + -8756088 * phi) * x^4 * y^4 +
    (2682590 + 4340522 * phi) * x^3 * y^5 +
    (3423281 + 5538985 * phi) * x^2 * y^6 +
    (518986 + 839737 * phi) * x * y^7 +
    (10336 + 16724 * phi) * y^8

def part9 (x y : ℝ) : ℝ :=
  (-2550 + -4126 * phi) * x^8 * y +
    (-57885 + -93660 * phi) * x^7 * y^2 +
    (-411738 + -666206 * phi) * x^6 * y^3 +
    (-1102176 + -1783358 * phi) * x^5 * y^4 +
    (-396404 + -641396 * phi) * x^4 * y^5 +
    (743477 + 1202971 * phi) * x^3 * y^6 +
    (294390 + 476333 * phi) * x^2 * y^7 +
    (16148 + 26128 * phi) * x * y^8

def part10 (x y : ℝ) : ℝ :=
  (-1060 + -1715 * phi) * x^8 * y^2 +
    (-13807 + -22340 * phi) * x^7 * y^3 +
    (-83186 + -134598 * phi) * x^6 * y^4 +
    (-135836 + -219786 * phi) * x^5 * y^5 +
    (39437 + 63811 * phi) * x^4 * y^6 +
    (74008 + 119747 * phi) * x^3 * y^7 +
    (9336 + 15106 * phi) * x^2 * y^8

def part11 (x y : ℝ) : ℝ :=
  (-108 + -175 * phi) * x^8 * y^3 +
    (-1855 + -3002 * phi) * x^7 * y^4 +
    (-10950 + -17717 * phi) * x^6 * y^5 +
    (-5997 + -9705 * phi) * x^5 * y^6 +
    (7712 + 12481 * phi) * x^4 * y^7 +
    (2436 + 3942 * phi) * x^3 * y^8

def part12 (x y : ℝ) : ℝ :=
  (20 + 33 * phi) * x^8 * y^4 +
    (-227 + -365 * phi) * x^7 * y^5 +
    (-685 + -1108 * phi) * x^6 * y^6 +
    (212 + 337 * phi) * x^5 * y^7 +
    (280 + 450 * phi) * x^4 * y^8

def part13 (x y : ℝ) : ℝ :=
  (4 + 4 * phi) * x^8 * y^5 +
    (-16 + -26 * phi) * x^7 * y^6 +
    (-6 + -10 * phi) * x^6 * y^7 +
    (8 + 20 * phi) * x^5 * y^8

def Qax (x y : ℝ) : ℝ :=
  part1 x y +
    part2 x y +
    part3 x y +
    part4 x y +
    part5 x y +
    part6 x y +
    part7 x y +
    part8 x y +
    part9 x y +
    part10 x y +
    part11 x y +
    part12 x y +
    part13 x y

end Golden.Fast
end
end PartPolyParts

/- Golden.PolyFactor -/
section PartPolyFactor
noncomputable section
namespace Golden.Fast

private def correction (x y : ℝ) : ℝ :=
  (-104884548 + -234529014 * phi) * x^2 +
    (-15302478 + 200311692 * phi) * x * y +
    89582088 * y^2 +
    (-181342538 + -405494231 * phi) * x^3 +
    (-249120625 + -151556854 * phi) * x^2 * y +
    (119178992 + 418049856 * phi) * x * y^2 +
    186957784 * y^3 +
    (-124598314 + -278609423 * phi) * x^4 +
    (-395324887 + -605366719 * phi) * x^3 * y +
    (-151197653 + 267278674 * phi) * x^2 * y^2 +
    (282013250 + 363320688 * phi) * x * y^3 +
    162481336 * y^4 +
    (-43742546 + -97816541 * phi) * x^5 +
    (-257358189 + -477630563 * phi) * x^4 * y +
    (-330715547 + -261878471 * phi) * x^3 * y^2 +
    (59196925 + 394242688 * phi) * x^2 * y^3 +
    (252050408 + 169365216 * phi) * x * y^4 +
    75746208 * y^5 +
    (-8531158 + -19056727 * phi) * x^6 +
    (-85065475 + -171222143 * phi) * x^5 * y +
    (-217769652 + -315665762 * phi) * x^4 * y^2 +
    (-120567005 + 46057509 * phi) * x^3 * y^3 +
    (118798665 + 219593494 * phi) * x^2 * y^4 +
    (118525663 + 45406383 * phi) * x * y^5 +
    20295482 * y^6 +
    (-938026 + -2112633 * phi) * x^7 +
    (-15337045 + -32129165 * phi) * x^6 * y +
    (-68729684 + -121710756 * phi) * x^5 * y^2 +
    (-95716898 + -92255198 * phi) * x^4 * y^3 +
    (-5173875 + 80688805 * phi) * x^3 * y^4 +
    (64912740 + 64417873 * phi) * x^2 * y^5 +
    (31874093 + 6916817 * phi) * x * y^6 +
    3088806 * y^7 +
    (-60042 + -126561 * phi) * x^8 +
    (-1522721 + -3302087 * phi) * x^7 * y +
    (-11393076 + -22112156 * phi) * x^6 * y^2 +
    (-29864206 + -44833052 * phi) * x^5 * y^3 +
    (-22229668 + -4829770 * phi) * x^4 * y^4 +
    (11552282 + 30628898 * phi) * x^3 * y^5 +
    (18300098 + 10355047 * phi) * x^2 * y^6 +
    (4856921 + 543873 * phi) * x * y^7 +
    256638 * y^8 +
    (-5168 + -3194 * phi) * x^9 +
    (-88364 + -179749 * phi) * x^8 * y +
    (-990734 + -2044784 * phi) * x^7 * y^2 +
    (-4582212 + -8161930 * phi) * x^6 * y^3 +
    (-7522376 + -8756088 * phi) * x^5 * y^4 +
    (-1974956 + 4340522 * phi) * x^4 * y^5 +
    (4403032 + 5538985 * phi) * x^3 * y^6 +
    (2836551 + 839737 * phi) * x^2 * y^7 +
    (415464 + 16724 * phi) * x * y^8 +
    (-6676 + -4126 * phi) * x^9 * y +
    (-46113 + -93660 * phi) * x^8 * y^2 +
    (-341992 + -666206 * phi) * x^7 * y^3 +
    (-1102454 + -1783358 * phi) * x^6 * y^4 +
    (-1066612 + -641396 * phi) * x^5 * y^5 +
    (244854 + 1202971 * phi) * x^4 * y^6 +
    (747043 + 476333 * phi) * x^3 * y^7 +
    (250380 + 26128 * phi) * x^2 * y^8 +
    (-2775 + -1715 * phi) * x^9 * y^2 +
    (-8079 + -22340 * phi) * x^8 * y^3 +
    (-72724 + -134598 * phi) * x^7 * y^4 +
    (-159674 + -219786 * phi) * x^6 * y^5 +
    (-67242 + 63811 * phi) * x^5 * y^6 +
    (83311 + 119747 * phi) * x^4 * y^7 +
    (66774 + 15106 * phi) * x^3 * y^8 +
    (-283 + -175 * phi) * x^9 * y^3 +
    (1375 + -3002 * phi) * x^8 * y^4 +
    (-10151 + -17717 * phi) * x^7 * y^5 +
    (-12594 + -9705 * phi) * x^6 * y^6 +
    (2605 + 12481 * phi) * x^5 * y^7 +
    (5970 + 3942 * phi) * x^4 * y^8 +
    (53 + 33 * phi) * x^9 * y^4 +
    (908 + -365 * phi) * x^8 * y^5 +
    (-835 + -1108 * phi) * x^7 * y^6 +
    (-185 + 337 * phi) * x^6 * y^7 +
    (-642 + 450 * phi) * x^5 * y^8 +
    (8 + 4 * phi) * x^9 * y^5 +
    (180 + -26 * phi) * x^8 * y^6 +
    (-16 + -10 * phi) * x^7 * y^7 +
    (-194 + 20 * phi) * x^6 * y^8 +
    16 * x^8 * y^7 +
    -16 * x^7 * y^8

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem factor_Q (x y : ℝ) :
    (rAx x+(2*y-x)*(tAx x+uAx x))*dAx y - (rAx y+(2*y-x)*tAx y)*dAx x =
    (y-phi^2*x)*Qax x y := by
  unfold rAx tAx uAx dAx Qax part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13
  have h := congrArg (fun z => correction x y * z) phi_sq
  unfold correction at h
  linear_combination h

end Golden.Fast
end
end PartPolyFactor

/- Golden.PolySign -/
section PartPolySign
noncomputable section
namespace Golden.Fast

set_option maxHeartbeats 6000000 in
theorem lo1 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part1 (16*x) (23*x+y) := by
  have e : part1 (16*x) (23*x+y) =
    (528236550 + 854704692 * phi) * x +
    (123799434 + 200311692 * phi) * y := by
    unfold part1
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg1 (_x y : ℝ) : ℝ :=
  (166094370 + 268746336 * phi) * y

set_option maxHeartbeats 6000000 in
private theorem hi1 (x y : ℝ) :
    part1 (16*x+2*y) (23*x+y) =
      (528236550 + 854704692 * phi) * x - neg1 x y := by
  unfold part1 neg1
  ring

theorem upper1 (x y z : ℝ) (_hx : 0 < x) (_hy : 0 ≤ y) (hz : y ≤ z) :
    part1 (16*x+2*z) (23*x+z) ≤ part1 (16*x+2*y) (23*x+y) := by
  rw [hi1, hi1]
  apply sub_le_sub_left
  unfold neg1
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo2 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part2 (16*x) (23*x+y) := by
  have e : part2 (16*x) (23*x+y) =
    (38051690412 + 61568928416 * phi) * x^2 +
    (10386298328 + 16805383712 * phi) * x * y +
    (258369020 + 418049856 * phi) * y^2 := by
    unfold part2
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg2 (x y : ℝ) : ℝ :=
  (9961386762 + 16117862356 * phi) * x * y +
    (931402422 + 1507040776 * phi) * y^2

set_option maxHeartbeats 6000000 in
private theorem hi2 (x y : ℝ) :
    part2 (16*x+2*y) (23*x+y) =
      (38051690412 + 61568928416 * phi) * x^2 - neg2 x y := by
  unfold part2 neg2
  ring

theorem upper2 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part2 (16*x+2*z) (23*x+z) ≤ part2 (16*x+2*y) (23*x+y) := by
  rw [hi2, hi2]
  apply sub_le_sub_left
  unfold neg2
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo3 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part3 (16*x) (23*x+y) := by
  have e : part3 (16*x) (23*x+y) =
    (1221968193066 + 1977186069552 * phi) * x^3 +
    (382150906690 + 618333155856 * phi) * x^2 * y +
    (18136569726 + 29345586256 * phi) * x * y^2 +
    (224544534 + 363320688 * phi) * y^3 := by
    unfold part3
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg3 (x y : ℝ) : ℝ :=
  (258294877644 + 417929891148 * phi) * x^2 * y +
    (58092100518 + 93994993116 * phi) * x * y^2 +
    (2319150432 + 3752464224 * phi) * y^3

set_option maxHeartbeats 6000000 in
private theorem hi3 (x y : ℝ) :
    part3 (16*x+2*y) (23*x+y) =
      (1221968193066 + 1977186069552 * phi) * x^3 - neg3 x y := by
  unfold part3 neg3
  ring

theorem upper3 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part3 (16*x+2*z) (23*x+z) ≤ part3 (16*x+2*y) (23*x+y) := by
  rw [hi3, hi3]
  apply sub_le_sub_left
  unfold neg3
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo4 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part4 (16*x) (23*x+y) := by
  have e : part4 (16*x) (23*x+y) =
    (23035108818020 + 37271589002208 * phi) * x^4 +
    (8166096075424 + 13213021005440 * phi) * x^3 * y +
    (559795554888 + 905768234560 * phi) * x^2 * y^2 +
    (13528444416 + 21889482880 * phi) * x * y^3 +
    (104673460 + 169365216 * phi) * y^4 := by
    unfold part4
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg4 (x y : ℝ) : ℝ :=
  (3793875732410 + 6138619884096 * phi) * x^3 * y +
    (1614213603690 + 2611852475868 * phi) * x^2 * y^2 +
    (134930445950 + 218322047664 * phi) * x * y^3 +
    (3384213490 + 5475772452 * phi) * y^4

set_option maxHeartbeats 6000000 in
private theorem hi4 (x y : ℝ) :
    part4 (16*x+2*y) (23*x+y) =
      (23035108818020 + 37271589002208 * phi) * x^4 - neg4 x y := by
  unfold part4 neg4
  ring

theorem upper4 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part4 (16*x+2*z) (23*x+z) ≤ part4 (16*x+2*y) (23*x+y) := by
  rw [hi4, hi4]
  apply sub_le_sub_left
  unfold neg4
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo5 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part5 (16*x) (23*x+y) := by
  have e : part5 (16*x) (23*x+y) =
    (282366813502032 + 456879101537337 * phi) * x^5 +
    (112817060562592 + 182541838501195 * phi) * x^4 * y +
    (10010311037536 + 16197023496730 * phi) * x^3 * y^2 +
    (355512996352 + 575232111542 * phi) * x^2 * y^3 +
    (5398669008 + 8735229949 * phi) * x * y^4 +
    (28062688 + 45406383 * phi) * y^5 := by
    unfold part5
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg5 (x y : ℝ) : ℝ :=
  (35052730116090 + 56716508728905 * phi) * x^4 * y +
    (26453679926400 + 42802953248970 * phi) * x^3 * y^2 +
    (3462429156180 + 5602328058390 * phi) * x^2 * y^3 +
    (177401055360 + 287040937215 * phi) * x * y^4 +
    (3217405986 + 5205872241 * phi) * y^5

set_option maxHeartbeats 6000000 in
private theorem hi5 (x y : ℝ) :
    part5 (16*x+2*y) (23*x+y) =
      (282366813502032 + 456879101537337 * phi) * x^5 - neg5 x y := by
  unfold part5 neg5
  ring

theorem upper5 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part5 (16*x+2*z) (23*x+z) ≤ part5 (16*x+2*y) (23*x+y) := by
  rw [hi5, hi5]
  apply sub_le_sub_left
  unfold neg5
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo6 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part6 (16*x) (23*x+y) := by
  have e : part6 (16*x) (23*x+y) =
    (2355201399786012 + 3810795914400369 * phi) * x^6 +
    (1059471114948200 + 1714260273953594 * phi) * x^5 * y +
    (114923996038100 + 185950931703167 * phi) * x^4 * y^2 +
    (5350921256560 + 8657972463852 * phi) * x^3 * y^3 +
    (119941957124 + 194070163295 * phi) * x^2 * y^4 +
    (1226925224 + 1985206714 * phi) * x * y^5 +
    (4274828 + 6916817 * phi) * y^6 := by
    unfold part6
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg6 (x y : ℝ) : ℝ :=
  (220107290688366 + 356141077862712 * phi) * x^5 * y +
    (285537711183630 + 462009721832835 * phi) * x^4 * y^2 +
    (51649222759980 + 83570197925160 * phi) * x^3 * y^3 +
    (4040836849920 + 6538211366565 * phi) * x^2 * y^4 +
    (148412466246 + 240136414752 * phi) * x * y^5 +
    (2095288302 + 3390247689 * phi) * y^6

set_option maxHeartbeats 6000000 in
private theorem hi6 (x y : ℝ) :
    part6 (16*x+2*y) (23*x+y) =
      (2355201399786012 + 3810795914400369 * phi) * x^6 - neg6 x y := by
  unfold part6 neg6
  ring

theorem upper6 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part6 (16*x+2*z) (23*x+z) ≤ part6 (16*x+2*y) (23*x+y) := by
  rw [hi6, hi6]
  apply sub_le_sub_left
  unfold neg6
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo7 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part7 (16*x) (23*x+y) := by
  have e : part7 (16*x) (23*x+y) =
    (13588891637375820 + 21987288595117143 * phi) * x^7 +
    (6912942960439612 + 11185376677682743 * phi) * x^6 * y +
    (886433053528924 + 1434278809481555 * phi) * x^5 * y^2 +
    (50903980729676 + 82364370981443 * phi) * x^4 * y^3 +
    (1500719021348 + 2428214384005 * phi) * x^3 * y^4 +
    (22710787956 + 36746826821 * phi) * x^2 * y^5 +
    (156513588 + 253244305 * phi) * x * y^6 +
    (336132 + 543873 * phi) * y^7 := by
    unfold part7
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg7 (x y : ℝ) : ℝ :=
  (1071487868120430 + 1733703749927643 * phi) * x^6 * y +
    (2146104765791640 + 3472470443134953 * phi) * x^5 * y^2 +
    (496806071354250 + 803849107510035 * phi) * x^4 * y^3 +
    (52496862738900 + 84941708056995 * phi) * x^3 * y^4 +
    (2920562264610 + 4725569002329 * phi) * x^2 * y^5 +
    (83147811360 + 134535984651 * phi) * x * y^6 +
    (956296230 + 1547319801 * phi) * y^7

set_option maxHeartbeats 6000000 in
private theorem hi7 (x y : ℝ) :
    part7 (16*x+2*y) (23*x+y) =
      (13588891637375820 + 21987288595117143 * phi) * x^7 - neg7 x y := by
  unfold part7 neg7
  ring

theorem upper7 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part7 (16*x+2*z) (23*x+z) ≤ part7 (16*x+2*y) (23*x+y) := by
  rw [hi7, hi7]
  apply sub_le_sub_left
  unfold neg7
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo8 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part8 (16*x) (23*x+y) := by
  have e : part8 (16*x) (23*x+y) =
    (54024476252802496 + 87413441399031364 * phi) * x^8 +
    (31444388312998240 + 50878089931970128 * phi) * x^7 * y +
    (4668890660030304 + 7554423880258528 * phi) * x^6 * y^2 +
    (318518242335968 + 515373347819856 * phi) * x^5 * y^3 +
    (11601463340640 + 18771562175432 * phi) * x^4 * y^4 +
    (231214661664 + 374113184368 * phi) * x^3 * y^5 +
    (2366364704 + 3828858560 * phi) * x^2 * y^6 +
    (10205600 + 16513008 * phi) * x * y^7 +
    (10336 + 16724 * phi) * y^8 := by
    unfold part8
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg8 (x y : ℝ) : ℝ :=
  (4933751834069204 + 7982977223412626 * phi) * x^7 * y +
    (11538672488742608 + 18669964228528382 * phi) * x^6 * y^2 +
    (3225797510313452 + 5219450040562178 * phi) * x^5 * y^3 +
    (428895460650680 + 693967438918070 * phi) * x^4 * y^4 +
    (32018988345068 + 51807811967462 * phi) * x^3 * y^5 +
    (1375651257248 + 2225850516362 * phi) * x^2 * y^6 +
    (31820517716 + 51486679814 * phi) * x * y^7 +
    (307406744 + 497394566 * phi) * y^8

set_option maxHeartbeats 6000000 in
private theorem hi8 (x y : ℝ) :
    part8 (16*x+2*y) (23*x+y) =
      (54024476252802496 + 87413441399031364 * phi) * x^8 - neg8 x y := by
  unfold part8 neg8
  ring

theorem upper8 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part8 (16*x+2*z) (23*x+z) ≤ part8 (16*x+2*y) (23*x+y) := by
  rw [hi8, hi8]
  apply sub_le_sub_left
  unfold neg8
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo9 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part9 (16*x) (23*x+y) := by
  have e : part9 (16*x) (23*x+y) =
    (144501091125955392 + 233807311238065152 * phi) * x^9 +
    (98451974919700480 + 159298554465608448 * phi) * x^8 * y +
    (16719024618538240 + 27051941393167104 * phi) * x^7 * y^2 +
    (1321648907070464 + 2138472385138432 * phi) * x^6 * y^3 +
    (57175493084544 + 92511876261632 * phi) * x^5 * y^4 +
    (1407526606848 + 2277425588480 * phi) * x^4 * y^5 +
    (19005806848 + 30752037120 * phi) * x^3 * y^6 +
    (122903552 + 198862080 * phi) * x^2 * y^7 +
    (258368 + 418048 * phi) * x * y^8 := by
    unfold part9
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg9 (x y : ℝ) : ℝ :=
  (22033725457738584 + 35651564480192544 * phi) * x^8 * y +
    (44537768291539992 + 72063695591251092 * phi) * x^7 * y^2 +
    (14335623239959056 + 23195537767894716 * phi) * x^6 * y^3 +
    (2286135536830248 + 3699046268483508 * phi) * x^5 * y^4 +
    (213924776102256 + 346137645778236 * phi) * x^4 * y^5 +
    (12299844016488 + 19901569662108 * phi) * x^3 * y^6 +
    (428371276944 + 693119405844 * phi) * x^2 * y^7 +
    (8305392792 + 13438410012 * phi) * x * y^8 +
    (68867736 + 111430356 * phi) * y^9

set_option maxHeartbeats 6000000 in
private theorem hi9 (x y : ℝ) :
    part9 (16*x+2*y) (23*x+y) =
      (144501091125955392 + 233807311238065152 * phi) * x^9 - neg9 x y := by
  unfold part9 neg9
  ring

theorem upper9 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part9 (16*x+2*z) (23*x+z) ≤ part9 (16*x+2*y) (23*x+y) := by
  rw [hi9, hi9]
  apply sub_le_sub_left
  unfold neg9
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo10 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part10 (16*x) (23*x+y) := by
  have e : part10 (16*x) (23*x+y) =
    (247083864723945472 + 399798521484661248 * phi) * x^10 +
    (205727905120436224 + 332876315496595456 * phi) * x^9 * y +
    (39708477656571904 + 64249765754587136 * phi) * x^8 * y^2 +
    (3573840018161664 + 5782595576307712 * phi) * x^7 * y^3 +
    (178639758249984 + 289045030566912 * phi) * x^6 * y^4 +
    (5210221133824 + 8430306721792 * phi) * x^5 * y^5 +
    (86790479872 + 140429813760 * phi) * x^4 * y^6 +
    (742899712 + 1202036736 * phi) * x^3 * y^7 +
    (2390016 + 3867136 * phi) * x^2 * y^8 := by
    unfold part10
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg10 (x y : ℝ) : ℝ :=
  (76884991195886080 + 124394939700289920 * phi) * x^9 * y +
    (120626340718010400 + 195174559850758200 * phi) * x^8 * y^2 +
    (43026279839117760 + 69617323245671640 * phi) * x^7 * y^3 +
    (7947869211665520 + 12859828998499080 * phi) * x^6 * y^4 +
    (891857442830112 + 1443046813037208 * phi) * x^5 * y^5 +
    (64196976762960 + 103872322058040 * phi) * x^4 * y^6 +
    (2987400057600 + 4833690150600 * phi) * x^3 * y^7 +
    (87048360720 + 140846509080 * phi) * x^2 * y^8 +
    (1445585440 + 2338994760 * phi) * x * y^9 +
    (10448912 + 16906608 * phi) * y^10

set_option maxHeartbeats 6000000 in
private theorem hi10 (x y : ℝ) :
    part10 (16*x+2*y) (23*x+y) =
      (247083864723945472 + 399798521484661248 * phi) * x^10 - neg10 x y := by
  unfold part10 neg10
  ring

theorem upper10 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part10 (16*x+2*z) (23*x+z) ≤ part10 (16*x+2*y) (23*x+y) := by
  rw [hi10, hi10]
  apply sub_le_sub_left
  unfold neg10
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo11 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part11 (16*x) (23*x+y) := by
  have e : part11 (16*x) (23*x+y) =
    (243911496092368896 + 395155514149134336 * phi) * x^11 +
    (270657093848924160 + 438104970365763584 * phi) * x^10 * y +
    (59311131044806656 + 95992662409969664 * phi) * x^9 * y^2 +
    (5998310471106560 + 9707516320940032 * phi) * x^8 * y^3 +
    (339160393154560 + 548873687482368 * phi) * x^7 * y^4 +
    (11361574846464 + 18386474500096 * phi) * x^6 * y^5 +
    (222875287552 + 360675246080 * phi) * x^5 * y^6 +
    (2341339136 + 3788898304 * phi) * x^4 * y^7 +
    (9977856 + 16146432 * phi) * x^3 * y^8 := by
    unfold part11
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg11 (x y : ℝ) : ℝ :=
  (172103743839725568 + 278107987480747008 * phi) * x^10 * y +
    (216225426674638080 + 349747550537796480 * phi) * x^9 * y^2 +
    (83178513607488480 + 134566252666537680 * phi) * x^8 * y^3 +
    (17347705461688320 + 28067205006101520 * phi) * x^7 * y^4 +
    (2263807030549536 + 3662808165515376 * phi) * x^6 * y^5 +
    (195558208742592 + 316418704003152 * phi) * x^5 * y^6 +
    (11387609523360 + 18425820350160 * phi) * x^4 * y^7 +
    (442830879360 + 716537075760 * phi) * x^3 * y^8 +
    (11032547040 + 17851807440 * phi) * x^2 * y^9 +
    (159339456 + 257830896 * phi) * x * y^10 +
    (1014912 + 1642272 * phi) * y^11

set_option maxHeartbeats 6000000 in
private theorem hi11 (x y : ℝ) :
    part11 (16*x+2*y) (23*x+y) =
      (243911496092368896 + 395155514149134336 * phi) * x^11 - neg11 x y := by
  unfold part11 neg11
  ring

theorem upper11 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part11 (16*x+2*z) (23*x+z) ≤ part11 (16*x+2*y) (23*x+y) := by
  rw [hi11, hi11]
  apply sub_le_sub_left
  unfold neg11
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo12 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part12 (16*x) (23*x+y) := by
  have e : part12 (16*x) (23*x+y) =
    (124453077957214208 + 169823232163184640 * phi) * x^12 +
    (205293551905406976 + 321407519582846976 * phi) * x^11 * y +
    (50725756638068736 + 80502452870709248 * phi) * x^10 * y^2 +
    (5680297798533120 + 9061973262073856 * phi) * x^9 * y^3 +
    (356008124743680 + 569549386416128 * phi) * x^8 * y^4 +
    (13325488357376 + 21356194299904 * phi) * x^7 * y^5 +
    (296098988032 + 475127087104 * phi) * x^6 * y^6 +
    (3598712832 + 5779750912 * phi) * x^5 * y^7 +
    (18350080 + 29491200 * phi) * x^4 * y^8 := by
    unfold part12
    ring
  rw [e]
  have := phi_pos
  positivity

private def neg12 (x y : ℝ) : ℝ :=
  (198245792886816768 + 347904250973061120 * phi) * x^11 * y +
    (222597463682039808 + 370482117382656000 * phi) * x^10 * y^2 +
    (91846788683141120 + 150886198008499200 * phi) * x^9 * y^3 +
    (21341580989235840 + 34852972626712800 * phi) * x^8 * y^4 +
    (3177879323845248 + 5172137586750240 * phi) * x^7 * y^5 +
    (320744037999552 + 520855851941280 * phi) * x^6 * y^6 +
    (22463291417472 + 36419282445600 * phi) * x^5 * y^7 +
    (1093876424640 + 1771273634400 * phi) * x^4 * y^8 +
    (36358033280 + 58813461600 * phi) * x^3 * y^9 +
    (786808128 + 1271651040 * phi) * x^2 * y^10 +
    (9992832 + 16138080 * phi) * x * y^11 +
    (56512 + 91200 * phi) * y^12

set_option maxHeartbeats 6000000 in
private theorem hi12 (x y : ℝ) :
    part12 (16*x+2*y) (23*x+y) =
      (124453077957214208 + 169823232163184640 * phi) * x^12 - neg12 x y := by
  unfold part12 neg12
  ring

theorem upper12 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part12 (16*x+2*z) (23*x+z) ≤ part12 (16*x+2*y) (23*x+y) := by
  rw [hi12, hi12]
  apply sub_le_sub_left
  unfold neg12
  have := phi_pos
  gcongr

set_option maxHeartbeats 6000000 in
theorem lo13 (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < part13 (16*x) (23*x+y) := by
  have e : part13 (16*x) (23*x+y) =
    (-211054565309546496 + 148450889567305728 * phi) * x^13 +
    (-17643633008181248 + 151891116306726912 * phi) * x^12 * y +
    (5226503222591488 + 37044199043891200 * phi) * x^11 * y^2 +
    (1083353725927424 + 4308173984890880 * phi) * x^10 * y^3 +
    (89351509770240 + 285958209536000 * phi) * x^9 * y^4 +
    (4021800665088 + 11479239622656 * phi) * x^8 * y^5 +
    (103750303744 + 276639514624 * phi) * x^7 * y^6 +
    (1442840576 + 3690987520 * phi) * x^6 * y^7 +
    (8388608 + 20971520 * phi) * x^5 * y^8 := by
    unfold part13
    ring
  rw [e]
  have := phi_pos
  have pos0 : 0 < (-211054565309546496 + 148450889567305728 * phi) := by linarith only [phi_bounds.1]
  have pos1 : 0 < (-17643633008181248 + 151891116306726912 * phi) := by linarith only [phi_bounds.1]
  positivity

private def neg13 (x y : ℝ) : ℝ :=
  (309881856737673216 + 43563147528241152 * phi) * x^12 * y +
    (189225608243576832 + 116035730688835584 * phi) * x^11 * y^2 +
    (65654555370160128 + 60099502524973056 * phi) * x^10 * y^3 +
    (14658646474045440 + 16504045955988480 * phi) * x^9 * y^4 +
    (2242033041233664 + 2874774674187648 * phi) * x^8 * y^5 +
    (242848206854784 + 341147868939648 * phi) * x^7 * y^6 +
    (18921433638528 + 28493868894336 * phi) * x^6 * y^7 +
    (1063023253632 + 1694169108864 * phi) * x^5 * y^8 +
    (42617662080 + 71343423360 * phi) * x^4 * y^9 +
    (1187305344 + 2079278208 * phi) * x^3 * y^10 +
    (21803904 + 39881088 * phi) * x^2 * y^11 +
    (236928 + 452736 * phi) * x * y^12 +
    (1152 + 2304 * phi) * y^13

set_option maxHeartbeats 6000000 in
private theorem hi13 (x y : ℝ) :
    part13 (16*x+2*y) (23*x+y) =
      (-211054565309546496 + 148450889567305728 * phi) * x^13 - neg13 x y := by
  unfold part13 neg13
  ring

theorem upper13 (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    part13 (16*x+2*z) (23*x+z) ≤ part13 (16*x+2*y) (23*x+y) := by
  rw [hi13, hi13]
  apply sub_le_sub_left
  unfold neg13
  have := phi_pos
  gcongr

theorem Qax_pos (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 < Qax (16*x) (23*x+y) := by
  unfold Qax
  exact add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (lo1 x y hx hy)
    (lo2 x y hx hy))
    (lo3 x y hx hy))
    (lo4 x y hx hy))
    (lo5 x y hx hy))
    (lo6 x y hx hy))
    (lo7 x y hx hy))
    (lo8 x y hx hy))
    (lo9 x y hx hy))
    (lo10 x y hx hy))
    (lo11 x y hx hy))
    (lo12 x y hx hy))
    (lo13 x y hx hy)

theorem Qax_anti (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ z) :
    Qax (16*x+2*z) (23*x+z) ≤ Qax (16*x+2*y) (23*x+y) := by
  unfold Qax
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (upper1 x y z hx hy hz)
    (upper2 x y z hx hy hz))
    (upper3 x y z hx hy hz))
    (upper4 x y z hx hy hz))
    (upper5 x y z hx hy hz))
    (upper6 x y z hx hy hz))
    (upper7 x y z hx hy hz))
    (upper8 x y z hx hy hz))
    (upper9 x y z hx hy hz))
    (upper10 x y z hx hy hz))
    (upper11 x y z hx hy hz))
    (upper12 x y z hx hy hz))
    (upper13 x y z hx hy hz)

theorem lo8strong (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    y^8 ≤ part8 (16*x) (23*x+y) := by
  have e : part8 (16*x) (23*x+y) =
    (54024476252802496 + 87413441399031364 * phi) * x^8 +
    (31444388312998240 + 50878089931970128 * phi) * x^7 * y +
    (4668890660030304 + 7554423880258528 * phi) * x^6 * y^2 +
    (318518242335968 + 515373347819856 * phi) * x^5 * y^3 +
    (11601463340640 + 18771562175432 * phi) * x^4 * y^4 +
    (231214661664 + 374113184368 * phi) * x^3 * y^5 +
    (2366364704 + 3828858560 * phi) * x^2 * y^6 +
    (10205600 + 16513008 * phi) * x * y^7 +
    (10336 + 16724 * phi) * y^8 := by
    unfold part8
    ring
  rw [e]
  have := phi_pos
  apply le_add_of_nonneg_of_le (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by linarith only [phi_pos])

theorem Qax_eighth (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    y^8 ≤ Qax (16*x) (23*x+y) := by
  unfold Qax
  linarith only [lo1 x y hx hy, lo2 x y hx hy, lo3 x y hx hy, lo4 x y hx hy, lo5 x y hx hy, lo6 x y hx hy, lo7 x y hx hy, lo8strong x y hx hy, lo9 x y hx hy, lo10 x y hx hy, lo11 x y hx hy, lo12 x y hx hy, lo13 x y hx hy]

end Golden.Fast
end
end PartPolySign

/- Golden.WeightsUnit -/
section PartWeightsUnit
/-!
The unit-slope weights are obtained using finitely many translations and a
single primitive.  The suffix 0 denotes a primitive and the prime denotes
a derivative.  All formulae are evaluated on the log scale.
-/

noncomputable section
namespace Golden.Fast

def W (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t) ^ 2

def P (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

def P0 (t : ℝ) : ℝ := Real.log (1 + Real.exp t)

def W' (t : ℝ) : ℝ :=
  W t * ((1 - Real.exp t) / (1 + Real.exp t))

def h0 (t : ℝ) : ℝ :=
  (2 * phi ^ 3 * P (t - 3 * ell) -
    phi * (P (t - ell) + P (t - 2 * ell) + P (t - 3 * ell))) / (phi + 2)

def h (t : ℝ) : ℝ :=
  (2 * phi ^ 3 * W (t - 3 * ell) -
    phi * (W (t - ell) + W (t - 2 * ell) + W (t - 3 * ell))) / (phi + 2)

def h' (t : ℝ) : ℝ :=
  (2 * phi ^ 3 * W' (t - 3 * ell) -
    phi * (W' (t - ell) + W' (t - 2 * ell) + W' (t - 3 * ell))) / (phi + 2)

def L0 (t : ℝ) : ℝ := (P0 (t - ell) - P0 (t - 3 * ell)) / (phi + 2)
def L (t : ℝ) : ℝ := (P (t - ell) - P (t - 3 * ell)) / (phi + 2)
def L' (t : ℝ) : ℝ := (W (t - ell) - W (t - 3 * ell)) / (phi + 2)

def j0 (t : ℝ) : ℝ := -mid * h0 t + (L0 t + L0 (t - ell) + L0 (t - 2 * ell))
def j (t : ℝ) : ℝ := -mid * h t + (L t + L (t - ell) + L (t - 2 * ell))
def j' (t : ℝ) : ℝ := -mid * h' t + (L' t + L' (t - ell) + L' (t - 2 * ell))

def k0 (t : ℝ) : ℝ := mid ^ 2 * h0 t + (L0 t - L0 (t - ell) - L0 (t - 2 * ell))
def k (t : ℝ) : ℝ := mid ^ 2 * h t + (L t - L (t - ell) - L (t - 2 * ell))
def k' (t : ℝ) : ℝ := mid ^ 2 * h' t + (L' t - L' (t - ell) - L' (t - 2 * ell))

def f (t : ℝ) : ℝ := h t + h' t
def A (t : ℝ) : ℝ := j t - j' t
def B (t : ℝ) : ℝ := k t

def dH (t z : ℝ) : ℝ := h0 t - h0 (t + Real.log z)
def dJ (t z : ℝ) : ℝ := j0 t - j0 (t + Real.log z)
def dK (t z : ℝ) : ℝ := k0 t - k0 (t + Real.log z)

def C (t z : ℝ) : ℝ := (1 - z) * (h t + j t) - z * dH t z - dJ t z
def E (t z : ℝ) : ℝ := dK t z

def C' (t z : ℝ) : ℝ :=
  -(h t + j t) - dH t z + h (t + Real.log z) + j (t + Real.log z) / z
def E' (t z : ℝ) : ℝ := -B (t + Real.log z) / z

theorem W_pos (t : ℝ) : 0 < W t := by
  unfold W
  positivity

theorem hasDerivAt_P0 (t : ℝ) : HasDerivAt P0 (P t) t := by
  have hp : 0 < 1 + Real.exp t := by positivity
  exact ((Real.hasDerivAt_exp t).const_add 1).log hp.ne'

theorem hasDerivAt_P (t : ℝ) : HasDerivAt P (W t) t := by
  have hp : 0 < 1 + Real.exp t := by positivity
  have he := Real.hasDerivAt_exp t
  unfold P W
  convert! he.div (he.const_add 1) hp.ne' using 1
  ring

theorem hasDerivAt_W (t : ℝ) : HasDerivAt W (W' t) t := by
  have hp : 0 < 1 + Real.exp t := by positivity
  have he := Real.hasDerivAt_exp t
  unfold W' W
  convert! he.div ((he.const_add 1).pow 2) (pow_pos hp 2).ne' using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem hasDerivAt_h0 (t : ℝ) : HasDerivAt h0 (h t) t := by
  have a1 := HasDerivAt.comp_sub_const t ell (hasDerivAt_P _)
  have a2 := HasDerivAt.comp_sub_const t (2 * ell) (hasDerivAt_P _)
  have a3 := HasDerivAt.comp_sub_const t (3 * ell) (hasDerivAt_P _)
  exact ((a3.const_mul (2 * phi ^ 3)).sub
    (((a1.add a2).add a3).const_mul phi)).div_const (phi + 2)

theorem hasDerivAt_h (t : ℝ) : HasDerivAt h (h' t) t := by
  have a1 := HasDerivAt.comp_sub_const t ell (hasDerivAt_W _)
  have a2 := HasDerivAt.comp_sub_const t (2 * ell) (hasDerivAt_W _)
  have a3 := HasDerivAt.comp_sub_const t (3 * ell) (hasDerivAt_W _)
  exact ((a3.const_mul (2 * phi ^ 3)).sub
    (((a1.add a2).add a3).const_mul phi)).div_const (phi + 2)

theorem hasDerivAt_L0 (t : ℝ) : HasDerivAt L0 (L t) t := by
  have a1 := HasDerivAt.comp_sub_const t ell (hasDerivAt_P0 _)
  have a3 := HasDerivAt.comp_sub_const t (3 * ell) (hasDerivAt_P0 _)
  exact (a1.sub a3).div_const (phi + 2)

theorem hasDerivAt_L (t : ℝ) : HasDerivAt L (L' t) t := by
  have a1 := HasDerivAt.comp_sub_const t ell (hasDerivAt_P _)
  have a3 := HasDerivAt.comp_sub_const t (3 * ell) (hasDerivAt_P _)
  exact (a1.sub a3).div_const (phi + 2)

theorem hasDerivAt_j0 (t : ℝ) : HasDerivAt j0 (j t) t := by
  have a1 := HasDerivAt.comp_sub_const t ell (hasDerivAt_L0 _)
  have a2 := HasDerivAt.comp_sub_const t (2 * ell) (hasDerivAt_L0 _)
  exact ((hasDerivAt_h0 t).const_mul (-mid)).add
    (((hasDerivAt_L0 t).add a1).add a2)

theorem hasDerivAt_j (t : ℝ) : HasDerivAt j (j' t) t := by
  have a1 := HasDerivAt.comp_sub_const t ell (hasDerivAt_L _)
  have a2 := HasDerivAt.comp_sub_const t (2 * ell) (hasDerivAt_L _)
  exact ((hasDerivAt_h t).const_mul (-mid)).add
    (((hasDerivAt_L t).add a1).add a2)

theorem hasDerivAt_k0 (t : ℝ) : HasDerivAt k0 (k t) t := by
  have a1 := HasDerivAt.comp_sub_const t ell (hasDerivAt_L0 _)
  have a2 := HasDerivAt.comp_sub_const t (2 * ell) (hasDerivAt_L0 _)
  exact ((hasDerivAt_h0 t).const_mul (mid ^ 2)).add
    (((hasDerivAt_L0 t).sub a1).sub a2)

theorem hasDerivAt_k (t : ℝ) : HasDerivAt k (k' t) t := by
  have a1 := HasDerivAt.comp_sub_const t ell (hasDerivAt_L _)
  have a2 := HasDerivAt.comp_sub_const t (2 * ell) (hasDerivAt_L _)
  exact ((hasDerivAt_h t).const_mul (mid ^ 2)).add
    (((hasDerivAt_L t).sub a1).sub a2)

theorem hasDerivAt_B (t : ℝ) : HasDerivAt B (k' t) t := hasDerivAt_k t

theorem hasDerivAt_C (t z : ℝ) (hz : 0 < z) : HasDerivAt (C t) (C' t z) z := by
  have he := (Real.hasDerivAt_log hz.ne').const_add t
  have hh := ((hasDerivAt_h0 _).comp z he).const_sub (h0 t)
  have hj := ((hasDerivAt_j0 _).comp z he).const_sub (j0 t)
  have hx := hasDerivAt_id' z
  have hd := (((hx.const_sub 1).mul_const (h t + j t)).sub (hx.mul hh)).sub hj
  unfold C' C dH dJ
  convert! hd using 1
  try simp only [Function.comp_apply]
  field_simp
  ring

theorem hasDerivAt_E (t z : ℝ) (hz : 0 < z) : HasDerivAt (E t) (E' t z) z := by
  have he := (Real.hasDerivAt_log hz.ne').const_add t
  have hk := ((hasDerivAt_k0 _).comp z he).const_sub (k0 t)
  unfold E E' B dK
  convert! hk using 1
  rw [div_eq_mul_inv, neg_mul]

theorem hasDerivAt_C' (t z : ℝ) (hz : 0 < z) :
    HasDerivAt (C' t) ((f (t + Real.log z) - A (t + Real.log z) / z) / z) z := by
  have he := (Real.hasDerivAt_log hz.ne').const_add t
  have hh := ((hasDerivAt_h0 _).comp z he).const_sub (h0 t)
  have hu := (hasDerivAt_h _).comp z he
  have hv := (hasDerivAt_j _).comp z he
  have hd := ((hh.const_sub (-(h t + j t))).add hu).add (hv.div (hasDerivAt_id' z) hz.ne')
  unfold C' dH f A
  convert! hd using 1
  try simp only [Function.comp_apply]
  field_simp
  ring

theorem C_one (t : ℝ) : C t 1 = 0 := by simp [C, dH, dJ]
theorem E_one (t : ℝ) : E t 1 = 0 := by simp [E, dK]

end Golden.Fast
end
end PartWeightsUnit

/- Golden.WeightsUnitPrimitive -/
section PartWeightsUnitPrimitive
/-! The log-height antiderivative of a moving hinge. -/

noncomputable section
namespace Golden.Fast

private theorem cont_W' : Continuous W' := by
  have hw : Continuous W := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_W t).continuousAt
  unfold W'
  fun_prop (disch := intro x; positivity)

private theorem cont_h' : Continuous h' := by
  have hw := cont_W'
  unfold h'
  fun_prop

theorem continuous_f : Continuous f := by
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_h t).continuousAt
  exact hh.add cont_h'

theorem continuous_A : Continuous A := by
  have hw : Continuous W := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_W t).continuousAt
  have hj : Continuous j := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_j t).continuousAt
  have hh := cont_h'
  unfold A j' L'
  fun_prop

theorem continuous_B : Continuous B :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_B t).continuousAt

private def prim (t z u : ℝ) : ℝ :=
  (Real.exp u - z) * h (t + u) - z * h0 (t + u) +
    (1 - z * Real.exp (-u)) * j (t + u) - j0 (t + u)

private theorem prim_deriv (t z u : ℝ) :
    HasDerivAt (prim t z)
      ((Real.exp u - z) * (f (t + u) - Real.exp (-u) * A (t + u))) u := by
  have hh := HasDerivAt.comp_const_add t u (hasDerivAt_h _)
  have hh0 := HasDerivAt.comp_const_add t u (hasDerivAt_h0 _)
  have hj := HasDerivAt.comp_const_add t u (hasDerivAt_j _)
  have hj0 := HasDerivAt.comp_const_add t u (hasDerivAt_j0 _)
  have hx := (Real.hasDerivAt_exp u).sub_const z
  have hy := ((((hasDerivAt_id' u).neg).exp).const_mul z).const_sub 1
  have hd := ((((hx.mul hh).sub (hh0.const_mul z)).add (hy.mul hj))).sub hj0
  unfold prim f A
  convert! hd using 1
  simp only [Pi.neg_apply, Real.exp_neg]
  have hp := Real.exp_pos u
  field_simp
  ring

theorem integral_C (t z : ℝ) (hz : 0 < z) :
    (∫ u in Real.log z..0, (Real.exp u - z) * (f (t + u) - Real.exp (-u) * A (t + u))) =
      C t z := by
  have hf := continuous_f
  have ha := continuous_A
  have hc : Continuous (fun u => (Real.exp u - z) *
      (f (t + u) - Real.exp (-u) * A (t + u))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => prim_deriv t z u)
    (hc.intervalIntegrable _ _)]
  unfold prim C dH dJ
  rw [Real.exp_neg (Real.log z), Real.exp_log hz, Real.exp_zero, neg_zero, Real.exp_zero,
    add_zero, mul_inv_cancel₀ hz.ne']
  ring

theorem integral_E (t z : ℝ) : (∫ u in Real.log z..0, B (t + u)) = E t z := by
  have hd (u : ℝ) : HasDerivAt (fun y => k0 (t + y)) (B (t + u)) u :=
    HasDerivAt.comp_const_add t u (hasDerivAt_k0 _)
  have hb := continuous_B
  have hc : Continuous (fun u => B (t + u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _)]
  simp only [E, dK, add_zero]

end Golden.Fast
end
end PartWeightsUnitPrimitive

/- Golden.WeightsUnitCenter -/
section PartWeightsUnitCenter
/-! Exact value and first variation at the golden shape. -/

noncomputable section
namespace Golden.Fast

theorem center_value (t : ℝ) :
    C t rho - C t mid - C t mid - E t rho = 0 := by
  simp only [C, E, dH, dJ, dK, log_rho, log_mid,
    show t + -3 * ell = t - 3 * ell by ring,
    show t + -ell = t - ell by ring]
  simp only [j0, k0, rho_eq, mid_sq, show t - ell - ell = t - 2 * ell by ring,
    show t - ell - 2 * ell = t - 3 * ell by ring]
  ring

private theorem center_atom (t : ℝ) :
    h t + j t / rho + B t / rho = 2 * phi ^ 3 * L t := by
  have hi : rho⁻¹ = phi ^ 3 := by simp [rho]
  rw [add_assoc, ← add_div]
  have e : j t + B t = -rho * h t + 2 * L t := by
    unfold B j k
    rw [mid_sq, rho_eq]
    ring
  rw [e, div_eq_mul_inv, add_mul, hi]
  have he : rho * phi ^ 3 = 1 := by rw [← hi, mul_inv_cancel₀ rho_pos.ne']
  linear_combination -(h t) * he

private theorem center_short (t : ℝ) :
    h t + j t / mid = phi * (L t + L (t - ell) + L (t - 2 * ell)) := by
  have hi : mid⁻¹ = phi := by simp [mid]
  rw [j, div_eq_mul_inv, hi]
  linear_combination -(h t) * mid_mul_phi

theorem center_deriv (t : ℝ) :
    C' t rho - C' t mid - E' t rho = 0 := by
  simp only [C', E', dH, log_rho, log_mid,
    show t + -3 * ell = t - 3 * ell by ring,
    show t + -ell = t - ell by ring]
  calc
    _ = h0 (t - 3 * ell) - h0 (t - ell) +
        (h (t - 3 * ell) + j (t - 3 * ell) / rho + B (t - 3 * ell) / rho) -
        (h (t - ell) + j (t - ell) / mid) := by ring
    _ = 0 := by
      rw [center_atom, center_short]
      unfold h0 L
      ring_nf

end Golden.Fast
end
end PartWeightsUnitCenter

/- Golden.RigidAxis -/
section PartRigidAxis
/-! Sign changes on the symmetric axis for the unit-slope weights. -/

noncomputable section
namespace Golden.Fast

def axisValue (t r : ℝ) : ℝ := C t r - 2*C t ((1+r)/2) - E t r

def axisSlope (t r : ℝ) : ℝ :=
  C' t r - C' t ((1+r)/2) + B (t + Real.log r) / r

theorem hasDerivAt_axisValue (t r : ℝ) (hr : 0 < r) :
    HasDerivAt (axisValue t) (axisSlope t r) r := by
  have hs := ((hasDerivAt_id' r).const_add 1).div_const 2
  have hc := ((hasDerivAt_C t ((1+r)/2) (by positivity)).comp r hs).const_mul 2
  have hd := ((hasDerivAt_C t r hr).sub hc).sub (hasDerivAt_E t r hr)
  unfold axisValue axisSlope
  convert! hd using 1
  unfold E'
  ring

theorem axisValue_rho (t : ℝ) : axisValue t rho = 0 := by
  rw [axisValue,center_eq]
  linarith only [center_value t]

theorem axisValue_one (t : ℝ) : axisValue t 1 = 0 := by
  rw [axisValue,show ((1:ℝ)+1)/2 = 1 by norm_num,C_one,E_one]
  norm_num

theorem axis_mean (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ axisSlope t x = (axisValue t b - axisValue t a)/(b-a) := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (axisValue t) (axisSlope t) hab
    (fun x h => (hasDerivAt_axisValue t x (ha.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun x h => hasDerivAt_axisValue t x (ha.trans h.1))
  exact ⟨x,hx.1,hx.2,h⟩

structure AxisSigns (t : ℝ) : Prop where
  left : ∀ r : ℝ, 0 < r → r < rho → 0 < axisSlope t r
  middle : ∀ r : ℝ, rho < r → r ≤ 8/15 → axisSlope t r < 0
  right : ∀ x y : ℝ, 8/15 ≤ x → x < y → y ≤ 1 →
    0 ≤ axisSlope t x → 0 ≤ axisSlope t y

/-- A positive value to the right of rho would force a positive derivative
followed by a negative one. To the left a single mean-value point suffices. -/
theorem AxisSigns.nonpos {t : ℝ} (hs : AxisSigns t) (r : ℝ) (hr : 0 < r)
    (hr' : r ≤ 1) : axisValue t r ≤ 0 := by
  by_contra! hp
  rcases lt_trichotomy r rho with h | h | h
  · obtain ⟨x,hx,hx',he⟩ := axis_mean t hr h
    rw [axisValue_rho] at he
    have hn : axisSlope t x < 0 := he.trans_lt
      (div_neg_of_neg_of_pos (sub_neg.mpr hp) (sub_pos.mpr h))
    exact hn.not_ge (hs.left x (hr.trans hx) hx').le
  · rw [h,axisValue_rho] at hp
    exact lt_irrefl _ hp
  have hr1 : r < 1 := hr'.lt_of_ne (fun he => by
    rw [he,axisValue_one] at hp
    exact lt_irrefl _ hp)
  obtain ⟨x,hx,hx',he⟩ := axis_mean t rho_pos h
  obtain ⟨y,hy,hy',he'⟩ := axis_mean t hr hr1
  rw [axisValue_rho,sub_zero] at he
  rw [axisValue_one] at he'
  have hpos : 0 < axisSlope t x := (div_pos hp (sub_pos.mpr h)).trans_eq he.symm
  have hneg : axisSlope t y < 0 := he'.trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr hp) (sub_pos.mpr hr1))
  rcases le_or_gt x (8/15) with hsmall | hlarge
  · exact (hs.middle x hx hsmall).not_ge hpos.le
  exact hneg.not_ge (hs.right x y hlarge.le (hx'.trans hy) hy'.le hpos.le)

theorem axis_factor (z r : ℝ) :
    z*((1+r)/2) - phi^2*(z*r) = z*(phi^2-1/2)*(rho-r) := by
  have he : phi^2 * rho = mid := by
    have hp := phi_pos
    unfold rho mid
    field_simp
  have hc : (phi^2-1/2) * rho = 1/2 := by linarith only [he,center_eq]
  linarith only [congrArg (fun w : ℝ => z*w) hc]

theorem axis_factor_pos (z : ℝ) (hz : 0 < z) :
    0 < z*(phi^2-1/2) :=
  mul_pos hz (by linarith only [phi_sq,phi_pos])

private theorem axis_first {Q : ℝ → ℝ → ℝ}
    (hQ : ∀ u v : ℝ, 0 < u → 0 ≤ v → 0 < Q (16*u) (23*u+v))
    {z r : ℝ} (hz : 0 < z) (hr : 0 < r) (hr' : r ≤ 8/15) :
    0 < Q (z*r) (z*((1+r)/2)) := by
  have hv : 0 ≤ z*(8-15*r)/16 := by
    have h : 0 ≤ 8-15*r := by linarith
    positivity
  have h := hQ (z*r/16) _ (by positivity) hv
  rwa [show 16*(z*r/16) = z*r by ring,
    show 23*(z*r/16) + z*(8-15*r)/16 = z*((1+r)/2) by ring] at h

theorem axis_second {Q : ℝ → ℝ → ℝ}
    (hmono : ∀ u v w : ℝ, 0 < u → 0 ≤ v → v ≤ w →
      Q (16*u+2*w) (23*u+w) ≤ Q (16*u+2*v) (23*u+v))
    {z x y : ℝ} (hz : 0 < z) (hx : 8/15 ≤ x) (hxy : x < y) :
    Q (z*y) (z*((1+y)/2)) ≤ Q (z*x) (z*((1+x)/2)) := by
  have hv : 0 ≤ z*(x-8/15)/2 := by
    have hh := sub_nonneg.mpr hx
    positivity
  have hvw : z*(x-8/15)/2 ≤ z*(y-8/15)/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hxy.le _) hz.le) (by norm_num)
  have h := hmono (z/30) _ _ (by positivity) hv hvw
  have ex (r : ℝ) : 16*(z/30)+2*(z*(r-8/15)/2) = z*r := by ring
  have ey (r : ℝ) : 23*(z/30)+z*(r-8/15)/2 = z*((1+r)/2) := by ring
  rwa [ex,ey,ex,ey] at h

variable (D : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (hD : ∀ x : ℝ, 0 < x → 0 < D x)
    (hQ : ∀ u v : ℝ, 0 < u → 0 ≤ v → 0 < Q (16*u) (23*u+v))
    (hmono : ∀ u v w : ℝ, 0 < u → 0 ≤ v → v ≤ w →
      Q (16*u+2*w) (23*u+w) ≤ Q (16*u+2*v) (23*u+v))
    (t : ℝ)
    (hfac : ∀ r : ℝ, 0 < r → r ≤ 1 →
      let x := Real.exp t * r
      let y := Real.exp t * ((1+r)/2)
      (phi+2)*D x*D y*(C' t r - C' t ((1+r)/2) + B (t + Real.log r) / r) =
        (y-phi^2*x)*Q x y)

include hD hQ hmono hfac in
theorem axis_signs : AxisSigns t := by
  let z := Real.exp t
  have hz : 0 < z := Real.exp_pos t
  let den := fun r : ℝ => (phi+2)*D (z*r)*D (z*((1+r)/2))
  have hd (r : ℝ) (hr : 0 < r) : 0 < den r :=
    mul_pos (mul_pos (by linarith only [phi_pos]) (hD _ (mul_pos hz hr)))
      (hD _ (by positivity))
  have he (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
      den r * axisSlope t r =
      z*(phi^2-1/2)*(rho-r)*Q (z*r) (z*((1+r)/2)) := by
    rw [← axis_factor]
    exact hfac r hr hr'
  have hp := axis_factor_pos z hz
  have hb : rho < 8/15 := by linarith only [rho_bounds.2]
  constructor
  · intro r hr hr'
    have hq := axis_first hQ hz hr (hr'.trans hb).le
    apply (mul_pos_iff_of_pos_left (hd r hr)).mp
    rw [he r hr (by linarith)]
    exact mul_pos (mul_pos hp (sub_pos.mpr hr')) hq
  · intro r hr hr'
    have hr0 := rho_pos.trans hr
    have hq := axis_first hQ hz hr0 hr'
    by_contra! h
    have hh := mul_nonneg (hd r hr0).le h
    rw [he r hr0 (by linarith)] at hh
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (sub_neg.mpr hr)) hq).not_ge hh
  · intro x y hx hxy hy hs
    have hx' := hb.trans_le hx
    have hx0 := rho_pos.trans hx'
    have hy0 := hx0.trans hxy
    have h := mul_nonneg (hd x hx0).le hs
    rw [he x hx0 (hxy.le.trans hy)] at h
    have hq : Q (z*x) (z*((1+x)/2)) ≤ 0 := by
      by_contra! hn
      exact (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hp (sub_neg.mpr hx')) hn).not_ge h
    apply (mul_nonneg_iff_of_pos_left (hd y hy0)).mp
    rw [he y hy0 hy]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_neg_of_pos_of_neg hp (sub_neg.mpr (hx'.trans hxy))).le
      ((axis_second hmono hz hx hxy).trans hq)

include hD hQ hmono hfac in
theorem axis_nonpos (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    C t r - 2*C t ((1+r)/2) - E t r ≤ 0 :=
  (axis_signs D Q hD hQ hmono t hfac).nonpos r hr hr'

end Golden.Fast
end
end PartRigidAxis

/- Golden.WeightsUnitAxisCert -/
section PartWeightsUnitAxisCert
/-!
Numerators over a common denominator. Each certificate explicitly reduces
the unreduced coefficient of phi^2 using the defining equation of phi.
-/

noncomputable section
namespace Golden.Fast.Axis

def p1 (x : ℝ) : ℝ :=
  (4181 + 6765 * phi) * x +
    (8739 + 14140 * phi) * x ^ 2 +
    (7430 + 12022 * phi) * x ^ 3 +
    (3330 + 5388 * phi) * x ^ 4 +
    (848 + 1372 * phi) * x ^ 5 +
    (122 + 198 * phi) * x ^ 6 +
    (9 + 15 * phi) * x ^ 7 +
    x ^ 8

def p2 (x : ℝ) : ℝ :=
  (2584 + 4181 * phi) * x +
    (6011 + 9726 * phi) * x ^ 2 +
    (5634 + 9116 * phi) * x ^ 3 +
    (2744 + 4440 * phi) * x ^ 4 +
    (748 + 1210 * phi) * x ^ 5 +
    (114 + 184 * phi) * x ^ 6 +
    (8 + 15 * phi) * x ^ 7 +
    x ^ 8

def p3 (x : ℝ) : ℝ :=
  (1597 + 2584 * phi) * x +
    (3948 + 6388 * phi) * x ^ 2 +
    (3969 + 6422 * phi) * x ^ 3 +
    (2089 + 3380 * phi) * x ^ 4 +
    (617 + 998 * phi) * x ^ 5 +
    (101 + 164 * phi) * x ^ 6 +
    (8 + 14 * phi) * x ^ 7 +
    x ^ 8

def p4 (x : ℝ) : ℝ :=
  (987 + 1597 * phi) * x +
    (2529 + 4092 * phi) * x ^ 2 +
    (2660 + 4304 * phi) * x ^ 3 +
    (1482 + 2398 * phi) * x ^ 4 +
    (470 + 760 * phi) * x ^ 5 +
    (84 + 136 * phi) * x ^ 6 +
    (7 + 13 * phi) * x ^ 7 +
    x ^ 8

def p5 (x : ℝ) : ℝ :=
  (610 + 987 * phi) * x +
    (1597 + 2584 * phi) * x ^ 2 +
    (1728 + 2796 * phi) * x ^ 3 +
    (1000 + 1618 * phi) * x ^ 4 +
    (334 + 540 * phi) * x ^ 5 +
    (64 + 104 * phi) * x ^ 6 +
    (6 + 11 * phi) * x ^ 7 +
    x ^ 8

def w1 (x : ℝ) : ℝ :=
  (4181 + 6765 * phi) * x +
    (6155 + 9959 * phi) * x ^ 2 +
    (3626 + 5867 * phi) * x ^ 3 +
    (1089 + 1762 * phi) * x ^ 4 +
    (175 + 283 * phi) * x ^ 5 +
    (14 + 23 * phi) * x ^ 6 +
    (1 * phi) * x ^ 7

def w2 (x : ℝ) : ℝ :=
  (2584 + 4181 * phi) * x +
    (5024 + 8129 * phi) * x ^ 2 +
    (3715 + 6011 * phi) * x ^ 3 +
    (1325 + 2144 * phi) * x ^ 4 +
    (242 + 391 * phi) * x ^ 5 +
    (21 + 35 * phi) * x ^ 6 +
    (1 + 1 * phi) * x ^ 7

def w3 (x : ℝ) : ℝ :=
  (1597 + 2584 * phi) * x +
    (3571 + 5778 * phi) * x ^ 2 +
    (3126 + 5058 * phi) * x ^ 3 +
    (1351 + 2186 * phi) * x ^ 4 +
    (298 + 482 * phi) * x ^ 5 +
    (31 + 50 * phi) * x ^ 6 +
    (1 + 2 * phi) * x ^ 7

def hAx (x : ℝ) : ℝ :=
  (6388 + 10336 * phi) * x ^ 2 +
    (9548 + 15449 * phi) * x ^ 3 +
    (5354 + 8663 * phi) * x ^ 4 +
    (1368 + 2213 * phi) * x ^ 5 +
    (154 + 250 * phi) * x ^ 6 +
    (6 + 10 * phi) * x ^ 7

set_option maxHeartbeats 1800000 in
theorem p1_eq (x : ℝ) : p1 x * (x + (1 * phi)) = x * dAx x := by
  unfold p1 dAx
  linear_combination (6765 * x +
    14140 * x ^ 2 +
    12022 * x ^ 3 +
    5388 * x ^ 4 +
    1372 * x ^ 5 +
    198 * x ^ 6 +
    15 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem w1_eq (x : ℝ) : w1 x * (x + (1 * phi)) = (1 * phi) * p1 x := by
  unfold w1 p1
  linear_combination (-4181 * x ^ 2 +
    -6155 * x ^ 3 +
    -3626 * x ^ 4 +
    -1089 * x ^ 5 +
    -175 * x ^ 6 +
    -14 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem p2_eq (x : ℝ) : p2 x * (x + (1 + 1 * phi)) = x * dAx x := by
  unfold p2 dAx
  linear_combination (4181 * x +
    9726 * x ^ 2 +
    9116 * x ^ 3 +
    4440 * x ^ 4 +
    1210 * x ^ 5 +
    184 * x ^ 6 +
    15 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem w2_eq (x : ℝ) : w2 x * (x + (1 + 1 * phi)) = (1 + 1 * phi) * p2 x := by
  unfold w2 p2
  linear_combination (-1597 * x ^ 2 +
    -3105 * x ^ 3 +
    -2296 * x ^ 4 +
    -819 * x ^ 5 +
    -149 * x ^ 6 +
    -14 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem p3_eq (x : ℝ) : p3 x * (x + (1 + 2 * phi)) = x * dAx x := by
  unfold p3 dAx
  linear_combination (5168 * x +
    12776 * x ^ 2 +
    12844 * x ^ 3 +
    6760 * x ^ 4 +
    1996 * x ^ 5 +
    328 * x ^ 6 +
    28 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem w3_eq (x : ℝ) : w3 x * (x + (1 + 2 * phi)) = (1 + 2 * phi) * p3 x := by
  unfold w3 p3
  linear_combination (-1220 * x ^ 2 +
    -2728 * x ^ 3 +
    -2388 * x ^ 4 +
    -1032 * x ^ 5 +
    -228 * x ^ 6 +
    -24 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem p4_eq (x : ℝ) : p4 x * (x + (2 + 3 * phi)) = x * dAx x := by
  unfold p4 dAx
  linear_combination (4791 * x +
    12276 * x ^ 2 +
    12912 * x ^ 3 +
    7194 * x ^ 4 +
    2280 * x ^ 5 +
    408 * x ^ 6 +
    39 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem p5_eq (x : ℝ) : p5 x * (x + (3 + 5 * phi)) = x * dAx x := by
  unfold p5 dAx
  linear_combination (4935 * x +
    12920 * x ^ 2 +
    13980 * x ^ 3 +
    8090 * x ^ 4 +
    2700 * x ^ 5 +
    520 * x ^ 6 +
    55 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem h_eq (x : ℝ) :
    2 * (1 + 2 * phi) * w3 x - phi * (w1 x + w2 x + w3 x) = hAx x := by
  unfold w1 w2 w3 hAx
  linear_combination (-3194 * x +
    -754 * x ^ 2 +
    3296 * x ^ 3 +
    2652 * x ^ 4 +
    772 * x ^ 5 +
    92 * x ^ 6 +
    4 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem r_eq (x : ℝ) :
    hAx x + (2 * (1 + 2 * phi) * p3 x - phi * (p1 x + p2 x + p3 x)) = rAx x := by
  unfold p1 p2 p3 hAx rAx
  linear_combination (-3194 * x +
    -4702 * x ^ 2 +
    -1872 * x ^ 3 +
    312 * x ^ 4 +
    412 * x ^ 5 +
    110 * x ^ 6 +
    12 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem t_eq (x : ℝ) :
    -(phi - 1) * hAx x + (p1 x - p3 x + (p2 x - p4 x) + (p3 x - p5 x)) =
      x * tAx x := by
  unfold p1 p2 p3 p4 p5 hAx tAx
  linear_combination (-10336 * x ^ 2 +
    -15449 * x ^ 3 +
    -8663 * x ^ 4 +
    -2213 * x ^ 5 +
    -250 * x ^ 6 +
    -10 * x ^ 7) * phi_sq

set_option maxHeartbeats 1800000 in
theorem u_eq (x : ℝ) :
    (2 - phi) * hAx x + (p1 x - p3 x - (p2 x - p4 x) - (p3 x - p5 x)) =
      x * uAx x := by
  unfold p1 p2 p3 p4 p5 hAx uAx
  linear_combination (-10336 * x ^ 2 +
    -15449 * x ^ 3 +
    -8663 * x ^ 4 +
    -2213 * x ^ 5 +
    -250 * x ^ 6 +
    -10 * x ^ 7) * phi_sq

end Golden.Fast.Axis
end
end PartWeightsUnitAxisCert

/- Golden.WeightsUnitAxis -/
section PartWeightsUnitAxis
/-! A rational expression for the first derivative on the symmetric axis. -/

noncomputable section
namespace Golden.Fast

theorem dAx_pos {x : ℝ} (hx : 0 < x) : 0 < dAx x := by
  have hp := phi_pos
  unfold dAx
  positivity

namespace Axis

private theorem at_ell : Real.exp ell = 1 * phi := by
  rw [ell, Real.exp_log phi_pos, one_mul]

private theorem at_ell2 : Real.exp (2 * ell) = 1 + 1 * phi := by
  rw [two_mul, Real.exp_add, at_ell]
  linear_combination phi_sq

private theorem at_ell3 : Real.exp (3 * ell) = 1 + 2 * phi := by
  rw [show 3 * ell = 2 * ell + ell by ring, Real.exp_add, at_ell2, at_ell]
  linear_combination phi_sq

private theorem at_ell4 : Real.exp (4 * ell) = 2 + 3 * phi := by
  rw [show 4 * ell = 3 * ell + ell by ring, Real.exp_add, at_ell3, at_ell]
  linear_combination 2 * phi_sq

private theorem at_ell5 : Real.exp (5 * ell) = 3 + 5 * phi := by
  rw [show 5 * ell = 4 * ell + ell by ring, Real.exp_add, at_ell4, at_ell]
  linear_combination 3 * phi_sq

private theorem phi_cube : phi ^ 3 = 1 + 2 * phi := by
  linear_combination (phi + 1) * phi_sq

private theorem eval_P (v : ℝ) {c b p : ℝ} (hb : Real.exp c = b)
    (hp : p * (Real.exp v + b) = Real.exp v * dAx (Real.exp v)) :
    dAx (Real.exp v) * P (v - c) = p := by
  have hbp : 0 < b := hb ▸ Real.exp_pos _
  have hx := Real.exp_pos v
  unfold P
  rw [Real.exp_sub, hb]
  field_simp
  linear_combination -hp

private theorem eval_W (v : ℝ) {c b p w : ℝ} (hb : Real.exp c = b)
    (hp : dAx (Real.exp v) * P (v - c) = p)
    (hw : w * (Real.exp v + b) = b * p) :
    dAx (Real.exp v) * W (v - c) = w := by
  have hbp : 0 < b := hb ▸ Real.exp_pos _
  have hx := Real.exp_pos v
  have he : W (v - c) = P (v - c) * (b / (Real.exp v + b)) := by
    unfold W P
    rw [Real.exp_sub, hb]
    field_simp
    ring
  rw [he, ← mul_assoc, hp]
  field_simp
  linear_combination -hw

private theorem data_at (v : ℝ) :
    let x := Real.exp v
    let o := (phi + 2) * dAx x
    o * (h v + h0 v) = rAx x ∧ o * j v = x * tAx x ∧ o * B v = x * uAx x := by
  let x := Real.exp v
  have hp : 0 < phi + 2 := by linarith [phi_pos]
  have ha := eval_P v at_ell (p1_eq x)
  have hb := eval_P v at_ell2 (p2_eq x)
  have hc := eval_P v at_ell3 (p3_eq x)
  have hd := eval_P v at_ell4 (p4_eq x)
  have he := eval_P v at_ell5 (p5_eq x)
  have wa := eval_W v at_ell ha (w1_eq x)
  have wb := eval_W v at_ell2 hb (w2_eq x)
  have wc := eval_W v at_ell3 hc (w3_eq x)
  have hh : (phi + 2) * dAx x * h v = hAx x := by
    unfold h
    rw [phi_cube]
    field_simp
    linear_combination 2 * (1 + 2 * phi) * wc - phi * (wa + wb + wc) + h_eq x
  have h0' : (phi + 2) * dAx x * h0 v =
      2 * (1 + 2 * phi) * p3 x - phi * (p1 x + p2 x + p3 x) := by
    unfold h0
    rw [phi_cube]
    field_simp
    linear_combination 2 * (1 + 2 * phi) * hc - phi * (ha + hb + hc)
  have l₁ : (phi + 2) * dAx x * L v = p1 x - p3 x := by
    unfold L
    field_simp
    rw [mul_comm ell (3 : ℝ)]
    linear_combination ha - hc
  have l₂ : (phi + 2) * dAx x * L (v - ell) = p2 x - p4 x := by
    unfold L
    rw [show v - ell - ell = v - 2 * ell by ring, show v - ell - 3 * ell = v - 4 * ell by ring]
    field_simp
    rw [mul_comm ell (4 : ℝ)]
    linear_combination hb - hd
  have l₃ : (phi + 2) * dAx x * L (v - 2 * ell) = p3 x - p5 x := by
    unfold L
    rw [show v - 2 * ell - ell = v - 3 * ell by ring,
      show v - 2 * ell - 3 * ell = v - 5 * ell by ring]
    field_simp
    rw [mul_comm ell (5 : ℝ)]
    linear_combination hc - he
  refine ⟨?_, ?_, ?_⟩
  · change (phi + 2) * dAx x * (h v + h0 v) = rAx x
    rw [mul_add, hh, h0']
    exact r_eq x
  · change (phi + 2) * dAx x * j v = x * tAx x
    rw [j, mid_eq]
    linear_combination -(phi - 1) * hh + l₁ + l₂ + l₃ + t_eq x
  · change (phi + 2) * dAx x * B v = x * uAx x
    rw [B, k, mid_sq, mid_eq]
    linear_combination (2 - phi) * hh + l₁ - l₂ - l₃ + u_eq x

private def offset (t : ℝ) : ℝ := -(h t + j t) - h0 t

private theorem slope (t r : ℝ) (hr : 0 < r) :
    let z := Real.exp t
    let x := z * r
    (phi + 2) * dAx x * (C' t r - offset t) = rAx x + z * tAx x ∧
    (phi + 2) * dAx x * (B (t + Real.log r) / r) = z * uAx x := by
  have he := data_at (t + Real.log r)
  rw [Real.exp_add, Real.exp_log hr] at he
  rcases he with ⟨h₁, h₂, h₃⟩
  dsimp only
  constructor
  · unfold C' offset dH
    field_simp
    linear_combination r * h₁ + h₂
  · field_simp
    linear_combination h₃

end Axis

theorem axis_rational (t r : ℝ) (hr : 0 < r) :
    let z := Real.exp t
    let x := z * r
    let y := z * ((1 + r) / 2)
    (phi + 2) * dAx x * dAx y *
      (C' t r - C' t ((1 + r) / 2) + B (t + Real.log r) / r) =
      (rAx x + z * (tAx x + uAx x)) * dAx y - (rAx y + z * tAx y) * dAx x := by
  have h₁ := Axis.slope t r hr
  have h₂ := Axis.slope t ((1 + r) / 2) (by positivity)
  dsimp only
  linear_combination dAx (Real.exp t * ((1 + r) / 2)) * (h₁.1 + h₁.2) -
    dAx (Real.exp t * r) * h₂.1

end Golden.Fast
end
end PartWeightsUnitAxis

/- Golden.Axis -/
section PartAxis
noncomputable section
open Real
namespace Golden.Fast

theorem slope_certificate (t r : ℝ) (hr : 0 < r) :
    let x := Real.exp t * r
    let y := Real.exp t * ((1+r)/2)
    (phi+2)*dAx x*dAx y*(C' t r - C' t ((1+r)/2) + B (t+Real.log r)/r) =
      (y-phi^2*x)*Qax x y := by
  have h := factor_Q (exp t * r) (exp t * ((1+r)/2))
  rw [show 2 * (exp t * ((1+r)/2)) - exp t*r = exp t by ring] at h
  exact (axis_rational t r hr).trans h

theorem signs (t : ℝ) : AxisSigns t :=
  axis_signs dAx Qax (fun _ h => dAx_pos h) Qax_pos Qax_anti t
    (fun r hr _ => slope_certificate t r hr)

theorem symmetric (t r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    C t r - 2*C t ((1+r)/2) - E t r ≤ 0 :=
  (signs t).nonpos r hr hr1

end Golden.Fast
end
end PartAxis

/- Golden.WeightsUnitMass -/
section PartWeightsUnitMass
/-! Exact total masses of the three dual weights. -/

noncomputable section
namespace Golden.Fast

open Filter MeasureTheory
open scoped Topology

private def Mass (g : ℝ → ℝ) (a : ℝ) : Prop := Integrable g ∧ (∫ t, g t) = a

namespace Mass
variable {g u : ℝ → ℝ} {a b : ℝ}

private theorem shift (hg : Mass g a) (c : ℝ) : Mass (fun t => g (t - c)) a := by
  exact ⟨hg.1.comp_sub_right c, (integral_sub_right_eq_self g c).trans hg.2⟩

private theorem add (hg : Mass g a) (hu : Mass u b) : Mass (fun t => g t + u t) (a + b) := by
  exact ⟨hg.1.add hu.1, by rw [integral_add hg.1 hu.1, hg.2, hu.2]⟩

private theorem sub (hg : Mass g a) (hu : Mass u b) : Mass (fun t => g t - u t) (a - b) := by
  exact ⟨hg.1.sub hu.1, by rw [integral_sub hg.1 hu.1, hg.2, hu.2]⟩

private theorem scale (hg : Mass g a) (c : ℝ) : Mass (fun t => c * g t) (c * a) := by
  exact ⟨hg.1.const_mul c, by rw [integral_const_mul, hg.2]⟩

private theorem divide (hg : Mass g a) (c : ℝ) : Mass (fun t => g t / c) (a / c) := by
  exact ⟨hg.1.div_const c, by rw [integral_div, hg.2]⟩

private theorem of_nonneg (hg : ∀ t, HasDerivAt g (u t) t)
    (hc : Continuous u) (hu : ∀ t, 0 ≤ u t)
    (hb : Tendsto g atBot (𝓝 0)) (ht : Tendsto g atTop (𝓝 a)) : Mass u a := by
  have hi : Integrable u := by
    refine integrable_of_intervalIntegral_norm_tendsto (a := fun t : ℝ => -t)
      (b := fun t : ℝ => t) a (fun t => hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    have hn : ∀ x : ℝ, ‖u x‖ = u x := fun x => (Real.norm_eq_abs _).trans (abs_of_nonneg (hu x))
    have he (t : ℝ) : (∫ x in -t..t, ‖u x‖) = g t - g (-t) := by
      simp_rw [hn]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
        (hc.intervalIntegrable _ _)
    simp_rw [he]
    simpa only [sub_zero] using! ht.sub (hb.comp tendsto_neg_atTop_atBot)
  exact ⟨hi, (integral_of_hasDerivAt_of_tendsto hg hi hb ht).trans (sub_zero _)⟩

end Mass

private theorem exp_bot :
    Tendsto (fun t : ℝ => Real.exp t) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot

private theorem P_bot : Tendsto P atBot (𝓝 0) := by
  simpa [P] using! exp_bot.div (exp_bot.const_add 1) (by positivity)

private theorem P_top : Tendsto P atTop (𝓝 1) := by
  have he : ∀ t, 1 - P (-t) = P t := by
    intro t
    have hp := Real.exp_pos t
    unfold P
    rw [Real.exp_neg]
    field_simp
    ring
  have h := (P_bot.comp tendsto_neg_atTop_atBot).const_sub 1
  simp only [Function.comp_def, he, sub_zero] at h
  exact h

private theorem P0_bot : Tendsto P0 atBot (𝓝 0) := by
  simpa [P0] using! (exp_bot.const_add 1).log (by norm_num)

private theorem P0_reflect (t : ℝ) : P0 t = t + P0 (-t) := by
  unfold P0
  calc
    _ = Real.log (Real.exp t * (1 + Real.exp (-t))) := by
      rw [Real.exp_neg, mul_add, mul_one, mul_inv_cancel₀ (Real.exp_pos _).ne', add_comm]
    _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]

private theorem sub_bot (c : ℝ) : Tendsto (fun t : ℝ => t - c) atBot atBot := by
  simp only [sub_eq_add_neg]
  exact tendsto_atBot_add_const_right _ (-c) tendsto_id

private theorem sub_top (c : ℝ) : Tendsto (fun t : ℝ => t - c) atTop atTop := by
  simp only [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ (-c) tendsto_id

private theorem L0_bot : Tendsto L0 atBot (𝓝 0) := by
  have h := ((P0_bot.comp (sub_bot ell)).sub (P0_bot.comp (sub_bot (3 * ell)))).div_const
    (phi + 2)
  simpa only [sub_self, zero_div] using! h

private theorem L0_top : Tendsto L0 atTop (𝓝 ((2 * ell) / (phi + 2))) := by
  have h (c : ℝ) := P0_bot.comp (tendsto_neg_atTop_atBot.comp (sub_top c))
  have hh := (((h ell).sub (h (3 * ell))).const_add (2 * ell)).div_const (phi + 2)
  simp only [sub_self, add_zero] at hh
  refine hh.congr (fun t => ?_)
  simp only [Function.comp_apply, L0]
  rw [P0_reflect (t - ell), P0_reflect (t - 3 * ell)]
  ring

private theorem mass_W : Mass W 1 := by
  apply Mass.of_nonneg hasDerivAt_P _ (fun t => (W_pos t).le) P_bot P_top
  exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_W t).continuousAt

theorem integrable_W : Integrable W := mass_W.1
theorem integral_W : (∫ t, W t) = 1 := mass_W.2

private theorem mass_L : Mass L ((2 * ell) / (phi + 2)) := by
  have hm : Monotone P := monotone_of_deriv_nonneg
    (fun t => (hasDerivAt_P t).differentiableAt)
    (fun t => by rw [(hasDerivAt_P t).deriv]; exact (W_pos t).le)
  refine Mass.of_nonneg hasDerivAt_L0 ?_ ?_ L0_bot L0_top
  · exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_L t).continuousAt
  · intro t
    exact div_nonneg (sub_nonneg.mpr (hm (show t - 3 * ell ≤ t - ell by
      linarith [ell_bounds.1]))) (by linarith [phi_pos])

private theorem W_bot : Tendsto W atBot (𝓝 0) := by
  simpa [W] using! exp_bot.div ((exp_bot.const_add 1).pow 2) (by positivity)

private theorem W_top : Tendsto W atTop (𝓝 0) := by
  have he (t : ℝ) : W (-t) = W t := by
    have hp := Real.exp_pos t
    unfold W
    rw [Real.exp_neg]
    field_simp
    ring
  simpa only [Function.comp_def, he] using! W_bot.comp tendsto_neg_atTop_atBot

private theorem abs_W'_le (t : ℝ) : |W' t| ≤ W t := by
  have h := W_pos t
  have hp := Real.exp_pos t
  unfold W'
  rw [abs_mul, abs_of_pos h]
  refine mul_le_of_le_one_right h.le ?_
  rw [abs_div, abs_of_pos (show 0 < 1 + Real.exp t by positivity)]
  exact (div_le_one (by positivity)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem mass_W' : Mass W' 0 := by
  have hc : Continuous W' := by
    have hc : Continuous W := continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_W x).continuousAt
    unfold W'
    fun_prop (disch := intro x; positivity)
  have hi : Integrable W' := integrable_W.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_W'_le t)
  exact ⟨hi, (integral_of_hasDerivAt_of_tendsto hasDerivAt_W hi W_bot W_top).trans (sub_self _)⟩

private theorem mass_h : Mass h 1 := by
  have a := mass_W.shift ell
  have b := mass_W.shift (2 * ell)
  have c := mass_W.shift (3 * ell)
  have he : (2 * phi ^ 3 * (1) - phi * (1 + 1 + 1)) / (phi + 2) =
      1 := by
    have hp : 0 < phi + 2 := by linarith [phi_pos]
    field_simp
    rw [phi_sq]
    nlinarith [phi_sq]
  rw [← he]
  exact ((c.scale (2 * phi ^ 3)).sub (((a.add b).add c).scale phi)).divide (phi + 2)

private theorem mass_h' : Mass h' 0 := by
  have a := mass_W'.shift ell
  have b := mass_W'.shift (2 * ell)
  have c := mass_W'.shift (3 * ell)
  have h := ((c.scale (2 * phi ^ 3)).sub (((a.add b).add c).scale phi)).divide (phi + 2)
  simpa only [mul_zero, add_zero, sub_zero, zero_div] using! h

private theorem mass_L' : Mass L' 0 := by
  have h := ((mass_W.shift ell).sub (mass_W.shift (3 * ell))).divide (phi + 2)
  simpa only [sub_self, zero_div] using! h

private theorem mass_f : Mass f 1 := by
  simpa only [add_zero] using! mass_h.add mass_h'

private theorem mass_A : Mass A alpha := by
  have h := (mass_h.scale (-mid)).add
    ((mass_L.add (mass_L.shift ell)).add (mass_L.shift (2 * ell)))
  have hp := (mass_h'.scale (-mid)).add
    ((mass_L'.add (mass_L'.shift ell)).add (mass_L'.shift (2 * ell)))
  convert! h.sub hp using 1
  rw [alpha_eq]
  ring

private theorem mass_B : Mass B beta := by
  have h := (mass_h.scale (mid ^ 2)).add
    ((mass_L.sub (mass_L.shift ell)).sub (mass_L.shift (2 * ell)))
  convert! h using 1
  rw [beta_eq]
  ring

theorem integrable_f : Integrable f := mass_f.1
theorem integrable_A : Integrable A := mass_A.1
theorem integrable_B : Integrable B := mass_B.1

theorem integral_f : (∫ t, f t) = 1 := mass_f.2
theorem integral_A : (∫ t, A t) = alpha := mass_A.2
theorem integral_B : (∫ t, B t) = beta := mass_B.2

end Golden.Fast
end
end PartWeightsUnitMass

/- Golden.WeightsUnitMoments -/
section PartWeightsUnitMoments
/-! Integrability of the two first exponential moments, using a two-sided tail bound. -/

noncomputable section
namespace Golden.Fast
open MeasureTheory

private theorem W_dom_of_nonpos {t : ℝ} (ht : t ≤ 0) : Real.exp t ≤ 4 * W t := by
  have he : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
  have hp := Real.exp_pos t
  have hs : (1 + Real.exp t) ^ 2 ≤ 4 := by nlinarith
  unfold W
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le]

private theorem W_dom (t : ℝ) : Real.exp (-|t|) ≤ 4 * W t := by
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht, neg_neg]
    exact W_dom_of_nonpos ht
  · rw [abs_of_nonneg ht]
    have he : W (-t) = W t := by
      have hp := Real.exp_pos t
      unfold W
      rw [Real.exp_neg]
      field_simp
      ring
    rw [← he]
    exact W_dom_of_nonpos (neg_nonpos.mpr ht)

private theorem absorb_exp {t u : ℝ} (hu : u ≤ |t|) :
    Real.exp u * min (Real.exp (2 * t)) (Real.exp (-2 * t)) ≤ 4 * W t := by
  refine le_trans ?_ (W_dom t)
  rcases le_total t 0 with ht | ht
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos u).le) ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    rw [abs_of_nonpos ht] at hu ⊢
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos u).le) ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    rw [abs_of_nonneg ht] at hu ⊢
    linarith

private theorem moment {M : ℝ} (hM : 0 < M) {g v : ℝ → ℝ}
    (hg : Continuous g) (hv : Continuous v) (hv' : ∀ t, v t ≤ |t|)
    (h : ∀ t, |g t| ≤ M * min (Real.exp (2 * t)) (Real.exp (-2 * t))) :
    Integrable (fun t => Real.exp (v t) * g t) := by
  refine (integrable_W.const_mul (M * 4)).mono'
    (hv.rexp.mul hg).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (v t) * (M * min (Real.exp (2 * t)) (Real.exp (-2 * t))) :=
      mul_le_mul_of_nonneg_left (h t) (Real.exp_pos _).le
    _ = M * (Real.exp (v t) * min (Real.exp (2 * t)) (Real.exp (-2 * t))) := by ring
    _ ≤ M * (4 * W t) := mul_le_mul_of_nonneg_left (absorb_exp (hv' t)) hM.le
    _ = _ := by ring

theorem fast_decay {M : ℝ} (hM : 0 < M)
    (h : ∀ t, |f t| + |A t| ≤ M * min (Real.exp (2 * t)) (Real.exp (-2 * t))) :
    Integrable (fun t => Real.exp t * f t) ∧
    Integrable (fun t => Real.exp (-t) * f t) ∧
    Integrable (fun t => Real.exp t * |A t|) ∧
    Integrable (fun t => Real.exp (-t) * |A t|) := by
  have hf (t : ℝ) := (le_add_of_nonneg_right (a := |f t|) (abs_nonneg (A t))).trans (h t)
  have ha (t : ℝ) : |(|A t|)| ≤ M * min (Real.exp (2 * t)) (Real.exp (-2 * t)) := by
    rw [abs_abs]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (h t)
  exact ⟨moment hM continuous_f continuous_id le_abs_self hf,
    moment hM continuous_f continuous_id.neg neg_le_abs hf,
    moment hM continuous_A.abs continuous_id le_abs_self ha,
    moment hM continuous_A.abs continuous_id.neg neg_le_abs ha⟩

end Golden.Fast
end
end PartWeightsUnitMoments

/- Golden.CoerciveMVT -/
section PartCoerciveMVT
noncomputable section

namespace Golden.Coercive

/-- Use the mean-value theorem in a form that exposes a strict interior
point even when one of the two endpoint slopes is zero. -/
theorem mean {F dF : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (h : ∀ x, u ≤ x → x ≤ v → HasDerivAt F (dF x) x) :
    ∃ x, u < x ∧ x < v ∧ F v - F u = dF x * (v-u) := by
  obtain ⟨x, hx, hval⟩ := exists_hasDerivAt_eq_slope F dF huv
    (fun x hx => (h x hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx => h x hx.1.le hx.2.le)
  exact ⟨x, hx.1, hx.2, ((eq_div_iff (sub_pos.mpr huv).ne').mp hval).symm⟩

theorem mean_pos {F dF : ℝ → ℝ} {u v : ℝ} (huv : u < v) (hF : F u < F v)
    (h : ∀ x, u ≤ x → x ≤ v → HasDerivAt F (dF x) x) :
    ∃ x, u < x ∧ x < v ∧ 0 < dF x := by
  obtain ⟨x, hu, hv, e⟩ := mean huv h
  refine ⟨x, hu, hv, ?_⟩
  by_contra! hbad
  exact (sub_pos.mpr hF).not_ge (e.trans_le (mul_nonpos_of_nonpos_of_nonneg hbad
    (sub_nonneg.mpr huv.le)))

theorem mean_neg {F dF : ℝ → ℝ} {u v : ℝ} (huv : u < v) (hF : F v < F u)
    (h : ∀ x, u ≤ x → x ≤ v → HasDerivAt F (dF x) x) :
    ∃ x, u < x ∧ x < v ∧ dF x < 0 := by
  obtain ⟨x, hu, hv, e⟩ := mean huv h
  refine ⟨x, hu, hv, ?_⟩
  by_contra! hbad
  exact (sub_neg.mpr hF).not_ge ((mul_nonneg hbad (sub_nonneg.mpr huv.le)).trans e.ge)

theorem mean_zero {F dF : ℝ → ℝ} {u v : ℝ} (huv : u < v) (hF : F u = F v)
    (h : ∀ x, u ≤ x → x ≤ v → HasDerivAt F (dF x) x) :
    ∃ x, u < x ∧ x < v ∧ dF x = 0 := by
  obtain ⟨x, hu, hv, e⟩ := mean huv h
  rw [hF, sub_self] at e
  exact ⟨x, hu, hv, (mul_eq_zero.mp e.symm).resolve_right (sub_pos.mpr huv).ne'⟩

theorem mean_lower {F dF : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (h : ∀ x, u ≤ x → x ≤ v → HasDerivAt F (dF x) x)
    (hd : ∀ x, u ≤ x → x ≤ v → c ≤ dF x) :
    c * (v-u) ≤ F v - F u := by
  rcases huv.eq_or_lt with hEq | hlt
  · rw [hEq, sub_self, sub_self, mul_zero]
  obtain ⟨x, hu, hv, e⟩ := mean hlt h
  rw [e]
  exact mul_le_mul_of_nonneg_right (hd x hu.le hv.le) (sub_nonneg.mpr huv)

/-- A positive interior peak would force a negative second derivative. -/
theorem convex_between {F dF ddF : ℝ → ℝ} {u v : ℝ}
    (h : ∀ x, u ≤ x → x ≤ v → HasDerivAt F (dF x) x)
    (hd : ∀ x, u ≤ x → x ≤ v → HasDerivAt dF (ddF x) x)
    (hc : ∀ x, u ≤ x → x ≤ v → 0 ≤ ddF x)
    {M : ℝ} (hu : F u ≤ M) (hv : F v ≤ M) {x : ℝ} (hux : u ≤ x) (hxv : x ≤ v) :
    F x ≤ M := by
  by_contra! hbad
  have lu : u < x := hux.lt_of_ne fun e => (hu.trans_lt hbad).ne (congrArg F e)
  have lv : x < v := hxv.lt_of_ne fun e => (hv.trans_lt hbad).ne (congrArg F e.symm)
  obtain ⟨a, ha, hax, hda⟩ :=
    mean_pos lu (hu.trans_lt hbad) (fun y hy hy' => h y hy (hy'.trans hxv))
  obtain ⟨b, hxb, hb, hdb⟩ :=
    mean_neg lv (hv.trans_lt hbad) (fun y hy hy' => h y (hux.trans hy) hy')
  obtain ⟨c, lac, lcb, hc'⟩ := mean_neg (hax.trans hxb) (hdb.trans hda)
    (fun y hy hy' => hd y (ha.le.trans hy) (hy'.trans hb.le))
  exact hc'.not_ge (hc c (ha.trans lac).le (lcb.trans hb).le)

/-- A double zero followed by a zero leaves no positive values, provided
that the second derivative, once positive, stays strictly positive. -/
theorem double_zero {F dF ddF : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (h : ∀ x, 0 < x → x ≤ 1 → HasDerivAt F (dF x) x)
    (hd : ∀ x, 0 < x → x ≤ 1 → HasDerivAt dF (ddF x) x)
    (hc : ∀ x y, 0 < x → x < y → y ≤ 1 → 0 < ddF x → 0 < ddF y)
    (h0 : F s = 0) (h1 : dF s = 0) (h2 : F 1 = 0)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : F x ≤ 0 := by
  by_contra! hbad
  rcases lt_trichotomy x s with hxs | rfl | hsx
  · obtain ⟨a, hxa, has, hda⟩ := mean_neg hxs (h0.trans_lt hbad)
      (fun y hy hy' => h y (hx.trans_le hy) (hy'.trans hs'.le))
    obtain ⟨u, hau, hus, hdu⟩ := mean_pos has (hda.trans_eq h1.symm)
      (fun y hy hy' => hd y ((hx.trans hxa).trans_le hy) (hy'.trans hs'.le))
    obtain ⟨b, hsb, hb, hdb⟩ := mean_zero hs' (h0.trans h2.symm)
      (fun y hy hy' => h y (hs.trans_le hy) hy')
    obtain ⟨v, hsv, hvb, hdv⟩ := mean_zero hsb (h1.trans hdb.symm)
      (fun y hy hy' => hd y (hs.trans_le hy) (hy'.trans hb.le))
    exact (hc u v (hx.trans (hxa.trans hau)) (hus.trans hsv) (hvb.trans hb).le hdu).ne
      hdv.symm
  · exact hbad.ne h0.symm
  · have hx1 : x < 1 := hx'.lt_of_ne (fun e => hbad.ne ((congrArg F e).trans h2).symm)
    obtain ⟨a, hsa, hax, hda⟩ := mean_pos hsx (h0.trans_lt hbad)
      (fun y hy hy' => h y (hs.trans_le hy) (hy'.trans hx'))
    obtain ⟨b, hxb, hb, hdb⟩ := mean_neg hx1 (h2.trans_lt hbad)
      (fun y hy hy' => h y (hx.trans_le hy) hy')
    obtain ⟨u, hsu, hua, hdu⟩ := mean_pos hsa (h1.trans_lt hda)
      (fun y hy hy' => hd y (hs.trans_le hy) (hy'.trans (hax.trans hx1).le))
    obtain ⟨v, hav, hvb, hdv⟩ := mean_neg (hax.trans hxb) (hdb.trans hda)
      (fun y hy hy' => hd y ((hs.trans hsa).trans_le hy) (hy'.trans hb.le))
    exact hdv.not_ge (hc u v (hs.trans hsu) (hua.trans hav) (hvb.trans hb).le hdu).le

end Golden.Coercive
end
end PartCoerciveMVT

/- Golden.CoerciveCriticalData -/
section PartCoerciveCriticalData
noncomputable section
namespace Golden.Coercive.Critical

structure Data (C C1 V w h w1 h1 : ℝ → ℝ) : Prop where
  C_deriv : ∀ x, 0 < x → HasDerivAt C (C1 x) x
  C1_deriv : ∀ x, 0 < x → HasDerivAt C1 (V x) x
  V_eq : ∀ x, 0 < x → V x = w x * h x
  w_deriv : ∀ x, 0 < x → HasDerivAt w (w1 x) x
  h_deriv : ∀ x, 0 < x → HasDerivAt h (h1 x) x
  w_pos : ∀ x, 0 < x → 0 < w x
  w1_neg : ∀ x, 0 < x → w1 x < 0
  h1_pos : ∀ x, 0 < x → 0 < h1 x
  wh1_anti : ∀ x y, 0 < x → x < y → w y * h1 y < w x * h1 x

def curve (w h : ℝ → ℝ) (s p : ℝ) : ℝ :=
  w p * h p + w (s-p) * h (s-p)

def curve1 (w h w1 h1 : ℝ → ℝ) (s p : ℝ) : ℝ :=
  w1 p * h p + w p * h1 p - (w1 (s-p)*h (s-p) + w (s-p)*h1 (s-p))

def arc (C : ℝ → ℝ) (s p : ℝ) : ℝ := C p + C (s-p)
def arc1 (C1 : ℝ → ℝ) (s p : ℝ) : ℝ := C1 p - C1 (s-p)

variable {C C1 V w h w1 h1 : ℝ → ℝ}
variable (d : Data C C1 V w h w1 h1)
include d

theorem h_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : h x ≤ h y := by
  rcases hxy.eq_or_lt with e | hlt
  · exact (congrArg h e).le
  by_contra! hbad
  obtain ⟨t,ht,_,hv⟩ := mean_neg hlt hbad (fun _ hu _ => d.h_deriv _ (hx.trans_le hu))
  exact hv.not_ge (d.h1_pos t (hx.trans ht)).le

theorem curve_deriv {s p : ℝ} (hp : 0 < p) (hq : 0 < s-p) :
    HasDerivAt (curve w h s) (curve1 w h w1 h1 s p) p := by
  have hi := (hasDerivAt_id' p).const_sub s
  have hleft := (d.w_deriv p hp).mul (d.h_deriv p hp)
  have hright := ((d.w_deriv _ hq).mul (d.h_deriv _ hq)).comp p hi
  unfold curve curve1
  convert! hleft.add hright using 1
  ring

theorem arc_deriv {s p : ℝ} (hp : 0 < p) (hq : 0 < s-p) :
    HasDerivAt (arc C s) (arc1 C1 s p) p := by
  have hi := (hasDerivAt_id' p).const_sub s
  unfold arc arc1
  convert! (d.C_deriv p hp).add ((d.C_deriv _ hq).comp p hi) using 1
  ring

theorem arc1_deriv {s p : ℝ} (hp : 0 < p) (hq : 0 < s-p) :
    HasDerivAt (arc1 C1 s) (curve w h s p) p := by
  have hi := (hasDerivAt_id' p).const_sub s
  unfold arc1 curve
  convert! (d.C1_deriv p hp).sub ((d.C1_deriv _ hq).comp p hi) using 1
  rw [d.V_eq p hp, d.V_eq _ hq]
  ring

end Golden.Coercive.Critical
end
end PartCoerciveCriticalData

/- Golden.CoerciveCritical -/
section PartCoerciveCritical
noncomputable section
namespace Golden.Coercive.Critical
variable {C C1 V w h w1 h1 : ℝ → ℝ}
variable (d : Data C C1 V w h w1 h1)
include d

/-- The second derivative cannot go from positive to negative on the
left half. Stop as soon as h reaches zero on the reflected half, so the
derivative of the curvature has the required sign throughout the test. -/
theorem no_reversal {s a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < s/2)
    (hleft : 0 < curve w h s a) (hright : curve w h s b < 0) : False := by
  have hp := ha.trans hab
  have hqa : 0 < s-a := by linarith
  have hqb : 0 < s-b := by linarith
  have hA : 0 < h (s-a) := by
    by_contra! hbad
    have ha' := (h_le d ha (show a ≤ s-a by linarith)).trans hbad
    exact hleft.not_ge (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (d.w_pos a ha).le ha')
      (mul_nonpos_of_nonneg_of_nonpos (d.w_pos _ hqa).le hbad))
  have hB : h b < 0 := by
    by_contra! hbad
    have hb' := hbad.trans (h_le d hp (show b ≤ s-b by linarith))
    exact hright.not_ge (add_nonneg (mul_nonneg (d.w_pos b hp).le hbad)
      (mul_nonneg (d.w_pos _ hqb).le hb'))
  have hend : ∃ c, a < c ∧ c ≤ b ∧ 0 ≤ h (s-c) ∧ curve w h s c < 0 := by
    by_cases hpos : 0 ≤ h (s-b)
    · exact ⟨b,hab,le_rfl,hpos,hright⟩
    have hcont : ContinuousOn h (Set.Icc (s-b) (s-a)) :=
      fun x hx => (d.h_deriv _ (hqb.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (show s-b ≤ s-a by linarith)
      hcont (show 0 ∈ Set.Icc (h (s-b)) (h (s-a)) from ⟨(not_le.mp hpos).le, hA.le⟩)
    have hx' : x < s-a := hx.2.lt_of_ne (fun he => hA.ne (hz.symm.trans (congrArg h he)))
    have hlo : a < s-x := by linarith
    have hhi : s-x ≤ b := by linarith [hx.1]
    have hzero : h (s-(s-x)) = 0 := by rw [sub_sub_cancel, hz]
    refine ⟨s-x,hlo,hhi,hzero.ge,?_⟩
    unfold curve
    rw [hzero,mul_zero,add_zero]
    exact mul_neg_of_pos_of_neg (d.w_pos _ (ha.trans hlo))
      ((h_le d (ha.trans hlo) hhi).trans_lt hB)
  obtain ⟨c,hac,hcb,hc,he⟩ := hend
  obtain ⟨y,hay,hyc,hy⟩ :=
    mean_neg (dF := curve1 w h w1 h1 s) hac (he.trans hleft)
      (fun x hx hx' => curve_deriv d (ha.trans_le hx) (show 0 < s-x by linarith))
  have hy0 := ha.trans hay
  have hqy : 0 < s-y := by linarith
  have hyl := (h_le d hy0 (hyc.le.trans hcb)).trans_lt hB
  have hyr := hc.trans (h_le d (show 0 < s-c by linarith) (show s-c ≤ s-y by linarith))
  have hw := d.wh1_anti y (s-y) hy0 (by linarith)
  have hinc := mul_pos_of_neg_of_neg (d.w1_neg y hy0) hyl
  have hdec := mul_nonpos_of_nonpos_of_nonneg (d.w1_neg _ hqy).le hyr
  unfold curve1 at hy
  linarith only [hy,hw,hinc,hdec]

theorem arc_min {s r p M : ℝ} (hr : 0 < r) (hp : r ≤ p) (hp' : p ≤ s/2)
    (hl : M ≤ arc C s r) (hm : M ≤ arc C s (s/2)) : M ≤ arc C s p := by
  by_contra! hbad
  have hp0 := hr.trans_le hp
  have hl' : r < p := hp.lt_of_ne (fun e => (hbad.trans_le hl).ne (congrArg (arc C s) e.symm))
  have hm' : p < s/2 := hp'.lt_of_ne (fun e => (hbad.trans_le hm).ne (congrArg (arc C s) e))
  have hd : ∀ x, r ≤ x → x ≤ s/2 → HasDerivAt (arc C s) (arc1 C1 s x) x :=
    fun _ hx hx' => arc_deriv d (hr.trans_le hx) (by linarith)
  have hd' : ∀ x, r ≤ x → x ≤ s/2 → HasDerivAt (arc1 C1 s) (curve w h s x) x :=
    fun _ hx hx' => arc1_deriv d (hr.trans_le hx) (by linarith)
  obtain ⟨x,hx,hxp,hsx⟩ := mean_neg hl' (hbad.trans_le hl)
    (fun _ hx hx' => hd _ hx (hx'.trans hp'))
  obtain ⟨y,hpy,hy,hsy⟩ := mean_pos hm' (hbad.trans_le hm)
    (fun _ hy hy' => hd _ (hp.trans hy) hy')
  obtain ⟨a,hxa,hay,ha⟩ := mean_pos (hxp.trans hpy) (hsx.trans hsy)
    (fun _ h₁ h₂ => hd' _ (hx.le.trans h₁) (h₂.trans hy.le))
  have hm0 : arc1 C1 s (s/2) = 0 := by
    unfold arc1
    rw [show s-s/2 = s/2 by ring, sub_self]
  obtain ⟨b,hyb,hb,hb'⟩ := mean_neg hy (hm0.trans_lt hsy)
    (fun _ h₁ h₂ => hd' _ ((hp.trans hpy.le).trans h₁) h₂)
  exact no_reversal d (hr.trans (hx.trans hxa)) (hay.trans hyb) hb ha hb'

theorem off_axis (hC : C 1 = 0) {r p q E : ℝ} (hr : 0 < r) (hp : r ≤ p)
    (hq : r ≤ q) (hs : p+q=1+r) (hE : 0 ≤ E)
    (hmid : C r - 2*C ((1+r)/2) - E ≤ 0) : C r - C p - C q - E ≤ 0 := by
  have hl : C r - E ≤ arc C (1+r) r := by
    unfold arc
    rw [add_sub_cancel_right,hC]
    linarith
  have hm : C r - E ≤ arc C (1+r) ((1+r)/2) := by
    unfold arc
    rw [show 1+r-(1+r)/2 = (1+r)/2 by ring]
    linarith
  rcases le_total p q with hpq | hqp
  · have he := arc_min d hr hp (by linarith : p ≤ (1+r)/2) hl hm
    unfold arc at he
    rw [show 1+r-p = q by linarith] at he
    linarith
  · have he := arc_min d hr hq (by linarith : q ≤ (1+r)/2) hl hm
    unfold arc at he
    rw [show 1+r-q = p by linarith] at he
    linarith

end Golden.Coercive.Critical
end
end PartCoerciveCritical

/- Golden.SweepRationalDefs -/
section PartSweepRationalDefs
/-! Expanded numerators and denominators for the unit-slope weights. -/

noncomputable section
namespace Golden.Fast

def nf (x : ℝ) : ℝ :=
  (4524 + 7320*phi) +
  (9456 + 15300*phi)*x +
  (7960 + 12880*phi)*x^2 +
  (3360 + 5436*phi)*x^3 +
  (708 + 1146*phi)*x^4 +
  (60 + 96*phi)*x^5

def na (x : ℝ) : ℝ :=
  (9984480 + 16155228*phi) +
  (23354434 + 37788268*phi)*x +
  (23024080 + 37253744*phi)*x^2 +
  (12262002 + 19840336*phi)*x^3 +
  (3734636 + 6042768*phi)*x^4 +
  (617762 + 999560*phi)*x^5 +
  (39332 + 63640*phi)*x^6 +
  (-2752 + -4452*phi)*x^7 +
  (-548 + -888*phi)*x^8 +
  (-24 + -36*phi)*x^9

def nb (x : ℝ) : ℝ :=
  (1398 + 2262*phi) +
  (1893 + 3063*phi)*x +
  (935 + 1513*phi)*x^2 +
  (193 + 311*phi)*x^3 +
  (12 + 22*phi)*x^4

def df (x : ℝ) : ℝ :=
  (1597 + 2584*phi) +
  (5922 + 9582*phi)*x +
  (9582 + 15504*phi)*x^2 +
  (8875 + 14360*phi)*x^3 +
  (5184 + 8388*phi)*x^4 +
  (1980 + 3204*phi)*x^5 +
  (495 + 800*phi)*x^6 +
  (78 + 126*phi)*x^7 +
  (6 + 12*phi)*x^8 +
  x^9

def da (x : ℝ) : ℝ :=
  (9227465 + 14930352*phi) +
  (38573940 + 62413946*phi)*x +
  (72277033 + 116946696*phi)*x^2 +
  (80283803 + 129901922*phi)*x^3 +
  (58920609 + 95335548*phi)*x^4 +
  (30140043 + 48767614*phi)*x^5 +
  (11044967 + 17871132*phi)*x^6 +
  (2932931 + 4745582*phi)*x^7 +
  (563815 + 912272*phi)*x^8 +
  (77421 + 125270*phi)*x^9 +
  (7375 + 11932*phi)*x^10 +
  (461 + 746*phi)*x^11 +
  (16 + 28*phi)*x^12 +
  x^13

def db (x : ℝ) : ℝ :=
  (6765 + 10946*phi) +
  (18321 + 29644*phi)*x +
  (20761 + 33592*phi)*x^2 +
  (12818 + 20740*phi)*x^3 +
  (4702 + 7608*phi)*x^4 +
  (1046 + 1692*phi)*x^5 +
  (137 + 222*phi)*x^6 +
  (9 + 16*phi)*x^7 +
  x^8

theorem nf_pos {x : ℝ} (hx : 0 < x) : 0 < nf x := by
  have hp := phi_pos
  unfold nf
  positivity

theorem nb_pos {x : ℝ} (hx : 0 < x) : 0 < nb x := by
  have hp := phi_pos
  unfold nb
  positivity

theorem df_pos {x : ℝ} (hx : 0 < x) : 0 < df x := by
  have hp := phi_pos
  unfold df
  positivity

theorem da_pos {x : ℝ} (hx : 0 < x) : 0 < da x := by
  have hp := phi_pos
  unfold da
  positivity

theorem db_pos {x : ℝ} (hx : 0 < x) : 0 < db x := by
  have hp := phi_pos
  unfold db
  positivity

end Golden.Fast
end
end PartSweepRationalDefs

/- Golden.EnvelopeRationalDefs -/
section PartEnvelopeRationalDefs
noncomputable section
namespace Golden.Fast

def w (z : ℝ) : ℝ := nf z / df z / (phi+2)
def a (z : ℝ) : ℝ := na z / nf z / ((z+phi^4)^2*(z+phi^5)^2)
def w' : ℝ → ℝ := deriv w
def a' : ℝ → ℝ := deriv a
def a'' : ℝ → ℝ := deriv a'

theorem w_pos {z : ℝ} (hz : 0 < z) : 0 < w z :=
  div_pos (div_pos (nf_pos hz) (df_pos hz)) (by linarith [phi_pos])

end Golden.Fast
end
end PartEnvelopeRationalDefs

/- Golden.CoerciveCriticalScale -/
section PartCoerciveCriticalScale
/-!
Factoring the second derivative into a positive decreasing weight
and an increasing factor.  The calculations use the unscaled variable
z = exp(t) x, where the weights are rational.
-/

noncomputable section
namespace Golden.Fast

structure AxisInputs : Prop where
  f_rat : ∀ t : ℝ, (phi+2)*f t*df (Real.exp t) = (Real.exp t)^2 * nf (Real.exp t)
  A_rat : ∀ t : ℝ, (phi+2)*A t*da (Real.exp t) = (Real.exp t)^2 * na (Real.exp t)
  da_factor : ∀ x : ℝ, da x = df x * ((x+phi^4)^2*(x+phi^5)^2)
  B_pos : ∀ t : ℝ, 0 < B t
  wd : ∀ z, 0 < z → HasDerivAt w (w' z) z
  ad : ∀ z, 0 < z → HasDerivAt a (a' z) z
  aad : ∀ z, 0 < z → HasDerivAt a' (a'' z) z
  wn : ∀ z, 0 < z → w' z < 0
  an : ∀ z, 0 < z → a' z < 0
  ap : ∀ z, 0 < z → 0 < a'' z

namespace Scaled

def wt (t x : ℝ) : ℝ := (Real.exp t)^2 * w (Real.exp t*x)
def wt' (t x : ℝ) : ℝ := (Real.exp t)^2 * (w' (Real.exp t*x) * Real.exp t)
def ht (t x : ℝ) : ℝ := x - a (Real.exp t*x)
def ht' (t x : ℝ) : ℝ := 1 - a' (Real.exp t*x) * Real.exp t
def V (t x : ℝ) : ℝ := (f (t+Real.log x) - A (t+Real.log x) / x) / x

private theorem factor {K x e F A NF NA D R : ℝ}
    (hK : 0 < K) (hx : 0 < x) (hNF : 0 < NF) (hD : 0 < D) (hR : 0 < R)
    (hf : K*F*D = (e*x)^2 * NF) (ha : K*A*(D*R) = (e*x)^2 * NA) :
    (F - A/x)/x = e^2 * (NF/D/K) * (x - NA/NF/R) := by
  field_simp
  linear_combination x*R*hf - ha

variable (d : AxisInputs)
include d

theorem V_eq (t x : ℝ) (hx : 0 < x) : V t x = wt t x * ht t x := by
  have hf := d.f_rat (t+Real.log x)
  have ha := d.A_rat (t+Real.log x)
  rw [Real.exp_add, Real.exp_log hx] at hf ha
  rw [d.da_factor] at ha
  have hz := mul_pos (Real.exp_pos t) hx
  have hp := phi_pos
  exact factor (by positivity) hx (nf_pos hz) (df_pos hz) (by positivity) hf ha

theorem wt_deriv (t x : ℝ) (hx : 0 < x) : HasDerivAt (wt t) (wt' t x) x := by
  have he := (hasDerivAt_id' x).const_mul (Real.exp t)
  have hd := (d.wd _ (mul_pos (Real.exp_pos t) hx)).comp x he
  unfold wt wt'
  convert! hd.const_mul ((Real.exp t)^2) using 1
  ring

theorem ht_deriv (t x : ℝ) (hx : 0 < x) : HasDerivAt (ht t) (ht' t x) x := by
  have he := (hasDerivAt_id' x).const_mul (Real.exp t)
  have hd := (d.ad _ (mul_pos (Real.exp_pos t) hx)).comp x he
  unfold ht ht'
  convert! (hasDerivAt_id' x).sub hd using 1
  ring

theorem wt'_neg (t x : ℝ) (hx : 0 < x) : wt' t x < 0 :=
  mul_neg_of_pos_of_neg (pow_pos (Real.exp_pos t) _)
    (mul_neg_of_neg_of_pos (d.wn _ (mul_pos (Real.exp_pos t) hx)) (Real.exp_pos t))

theorem ht'_pos (t x : ℝ) (hx : 0 < x) : 0 < ht' t x := by
  have hn := mul_neg_of_neg_of_pos (d.an _ (mul_pos (Real.exp_pos t) hx)) (Real.exp_pos t)
  unfold ht'
  linarith

theorem anti (t x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    wt t y * ht' t y < wt t x * ht' t x := by
  obtain ⟨u,hu,_,he⟩ := Coercive.mean hxy
    (fun _ h _ => wt_deriv d t _ (hx.trans_le h))
  have hn := wt'_neg d t u (hx.trans hu)
  have hw := sub_neg.mp (he.trans_lt (mul_neg_of_neg_of_pos hn (sub_pos.mpr hxy)))
  have hp := Real.exp_pos t
  have h0 := mul_pos hp hx
  have h1 := mul_lt_mul_of_pos_left hxy hp
  obtain ⟨v,hv,_,hf⟩ := Coercive.mean h1 (fun _ h _ => d.aad _ (h0.trans_le h))
  have ha := sub_pos.mp ((mul_pos (d.ap v (h0.trans hv)) (sub_pos.mpr h1)).trans_eq hf.symm)
  have hh : ht' t y < ht' t x := sub_lt_sub_left (mul_lt_mul_of_pos_right ha hp) _
  have hw0 : 0 < wt t x := mul_pos (pow_pos hp _) (w_pos h0)
  exact (mul_lt_mul_of_pos_right hw (ht'_pos d t y (hx.trans hxy))).trans
    (mul_lt_mul_of_pos_left hh hw0)

theorem data (t : ℝ) : Coercive.Critical.Data (C t) (C' t) (V t)
    (wt t) (ht t) (wt' t) (ht' t) where
  C_deriv := hasDerivAt_C t
  C1_deriv := hasDerivAt_C' t
  V_eq := V_eq d t
  w_deriv := wt_deriv d t
  h_deriv := ht_deriv d t
  w_pos := fun _ hx => mul_pos (pow_pos (Real.exp_pos t) _) (w_pos (mul_pos (Real.exp_pos t) hx))
  w1_neg := wt'_neg d t
  h1_pos := ht'_pos d t
  wh1_anti := anti d t

theorem E_nonneg (t r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : 0 ≤ E t r := by
  rcases hr1.eq_or_lt with h | h
  · rw [h,E_one]
  by_contra! hbad
  obtain ⟨x,hx,_,hp⟩ := Coercive.mean_pos h (hbad.trans_eq (E_one t).symm)
    (fun _ h _ => hasDerivAt_E t _ (hr.trans_le h))
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (d.B_pos _).le)
    (hr.trans hx).le)

theorem shape_max (t r p q : ℝ) (hr : 0 < r) (hp : r ≤ p)
    (hq : r ≤ q) (hs : p+q=1+r) :
    C t r - C t p - C t q - E t r ≤
      max (C t r - 2*C t ((1+r)/2) - E t r) (-E t r) := by
  let M := max (C t r - 2*C t ((1+r)/2) - E t r) (-E t r)
  have hl : C t r - 2*C t ((1+r)/2) - E t r ≤ M := le_max_left _ _
  have hu : -E t r ≤ M := le_max_right _ _
  have hb := Coercive.Critical.off_axis (data d t) (C_one t) hr hp hq hs
    (E := M + E t r) (by linarith) (by linarith)
  exact (sub_le_iff_le_add).mpr (sub_nonpos.mp hb)

theorem shape (t : ℝ) {r p q : ℝ} (hr : 0 < r) (hp : r ≤ p)
    (hq : r ≤ q) (hs : p+q=1+r) (hmid : C t r - 2*C t ((1+r)/2) - E t r ≤ 0) :
    C t r - C t p - C t q - E t r ≤ 0 :=
  Coercive.Critical.off_axis (data d t) (C_one t) hr hp hq hs
    (E_nonneg d t r hr (by linarith)) hmid

end Scaled
end Golden.Fast
end
end PartCoerciveCriticalScale

/- Golden.EnvelopeRationalCore -/
section PartEnvelopeRationalCore
/-! Elementary evaluation of polynomials with coefficients in ℤ[φ].
The generated certificates are checked by kernel reduction. -/
namespace Golden.Fast.Uni

abbrev Coeff := ℤ × ℤ
abbrev Poly := List Coeff

def plus (u v : Coeff) : Coeff := (u.1+v.1, u.2+v.2)
def neg (u : Coeff) : Coeff := (-u.1,-u.2)
def times (u v : Coeff) : Coeff :=
  (u.1*v.1+u.2*v.2, u.1*v.2+u.2*v.1+u.2*v.2)

def add : Poly → Poly → Poly
  | [], p => p
  | c::p, [] => c::p
  | c::p, d::r => plus c d :: add p r

def sub (p r : Poly) : Poly := add p (r.map neg)

def mul : Poly → Poly → Poly
  | [], _ => []
  | c::p, r => add (r.map (times c)) ((0,0)::mul p r)

def diff : Poly → Poly
  | [] => []
  | _::p => add p ((0,0)::diff p)

def positive : Poly → Bool
  | [] => false
  | c::p => decide (0 < c.1 ∧ 0 ≤ c.2) && p.all (fun d => decide (0 ≤ d.1 ∧ 0 ≤ d.2))

noncomputable section

def val (u : Coeff) : ℝ := (u.1:ℝ) + (u.2:ℝ)*phi
def eval : Poly → ℝ → ℝ
  | [], _ => 0
  | c::p, z => val c + z * eval p z

theorem val_mul (c d : Coeff) : val (times c d) = val c * val d := by
  simp only [val, times, Int.cast_add, Int.cast_mul]
  linarith only [congrArg (fun x : ℝ => x * (c.2:ℝ) * d.2) phi_sq]

theorem eval_add (p r : Poly) (z : ℝ) : eval (add p r) z = eval p z + eval r z := by
  induction p generalizing r with
  | nil => simp [add,eval]
  | cons c p ih =>
    cases r with
    | nil => simp [add,eval]
    | cons d r =>
      simp only [add,eval,ih,val,plus,Int.cast_add]
      ring

theorem eval_sub (p r : Poly) (z : ℝ) : eval (sub p r) z = eval p z - eval r z := by
  have h : eval (r.map neg) z = -eval r z := by
    induction r with
    | nil => simp [eval]
    | cons c r ih =>
      simp only [List.map_cons,eval,ih,val,neg,Int.cast_neg]
      ring
  rw [sub, eval_add, h, sub_eq_add_neg]

theorem eval_mul (p r : Poly) (z : ℝ) : eval (mul p r) z = eval p z * eval r z := by
  induction p with
  | nil => simp [mul,eval]
  | cons c p ih =>
    have h : eval (r.map (times c)) z = val c * eval r z := by
      clear ih
      induction r with
      | nil => simp [eval]
      | cons d r hr =>
        simp only [List.map_cons,eval,val_mul,hr]
        ring
    rw [mul,eval_add,h,eval,ih,eval]
    simp only [val, Int.cast_zero]
    ring

theorem eval_diff (p : Poly) (z : ℝ) : HasDerivAt (eval p) (eval (diff p) z) z := by
  induction p with
  | nil =>
    simpa only [eval,diff] using hasDerivAt_const z (0:ℝ)
  | cons c p ih =>
    have h := ((hasDerivAt_id' z).mul ih).const_add (val c)
    have he : eval (diff (c::p)) z = 1 * eval p z + z * eval (diff p) z := by
      rw [diff,eval_add,eval]
      simp [val]
    rw [he]
    exact h

theorem eval_pos {p : Poly} (hp : positive p = true) {z : ℝ} (hz : 0 < z) :
    0 < eval p z := by
  cases p with
  | nil => contradiction
  | cons c p =>
    simp only [positive, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
    have hnn : 0 ≤ eval p z := by
      have h := hp.2
      clear hp
      induction p with
      | nil => simp [eval]
      | cons d p ih =>
        obtain ⟨h₁,h₂⟩ := h d (List.mem_cons_self ..)
        have hn := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        have hφ := phi_pos
        rw [eval,val]
        positivity
    obtain ⟨⟨h₁,h₂⟩,_⟩ := hp
    have hφ := phi_pos
    rw [eval,val]
    positivity

end
end Golden.Fast.Uni
end PartEnvelopeRationalCore

/- Golden.EnvelopeRationalData -/
section PartEnvelopeRationalData
/-! Coefficients are generated in ascending order and checked here. -/
namespace Golden.Fast.Uni

def N : Poly :=
  [(4524, 7320),
   (9456, 15300),
   (7960, 12880),
   (3360, 5436),
   (708, 1146),
   (60, 96)]

def A : Poly :=
  [(9984480, 16155228),
   (23354434, 37788268),
   (23024080, 37253744),
   (12262002, 19840336),
   (3734636, 6042768),
   (617762, 999560),
   (39332, 63640),
   (-2752, -4452),
   (-548, -888),
   (-24, -36)]

def D : Poly :=
  [(1597, 2584),
   (5922, 9582),
   (9582, 15504),
   (8875, 14360),
   (5184, 8388),
   (1980, 3204),
   (495, 800),
   (78, 126),
   (6, 12),
   (1, 0)]

def L4 : Poly :=
  [(2, 3),
   (1, 0)]

def L5 : Poly :=
  [(3, 5),
   (1, 0)]

def den : Poly :=
  [(26139708, 42294936),
   (66977928, 108372564),
   (73934348, 119628288),
   (45772680, 74061752),
   (17374504, 28112538),
   (4163564, 6736788),
   (626596, 1013854),
   (56988, 92208),
   (2844, 4602),
   (60, 96)]

def pw : Poly :=
  [(42294936, 68434644),
   (221688416, 358699392),
   (534822780, 865361436),
   (786331200, 1272310608),
   (786008784, 1271788928),
   (563948712, 912488184),
   (298700340, 483307302),
   (118206248, 191261728),
   (34935204, 56526348),
   (7612152, 12316716),
   (1188040, 1922296),
   (125712, 203400),
   (8076, 13074),
   (240, 384),
   (0, 0)]

def pa : Poly :=
  [(210792801045912, 341069916676080),
   (986661680799360, 1596452134930464),
   (2149341743234192, 3477707993991872),
   (2890213867900384, 4676464273019120),
   (2682069611098744, 4339679790950980),
   (1818575526288272, 2942517012643152),
   (930380061875032, 1505386562569032),
   (365647659466176, 591630340923120),
   (111347211355608, 180163572525892),
   (26310240696960, 42570863699872),
   (4799397592200, 7765588429704),
   (667737614112, 1080422155200),
   (69376129288, 112252935196),
   (5198710432, 8411690176),
   (264814560, 428478960),
   (8189376, 13250688),
   (115800, 187368),
   (0, 0),
   (0, 0)]

def paa : Poly :=
  [(8849283744817315081728, 14318441875206366943680),
   (58096715111513422349184, 94002459685148354838912),
   (181219482504809348734080, 293219282116448456036544),
   (357880974044341288637888, 579063579930663122794112),
   (502987416600860659628448, 813850735973695649751648),
   (536068855749117034743936, 867377628912335836414656),
   (450629721388685254788448, 729134205547788207399392),
   (306710152005850471979232, 496267450640112801389472),
   (172092525209496800259264, 278451554998763941265856),
   (80592866624286843421472, 130401997448883114400768),
   (31761201770228692573728, 51390703987773352697376),
   (10585237426606799685504, 17127273935237272416288),
   (2989923948966618904128, 4837798573205295430176),
   (715637851677326680032, 1157926367649870515424),
   (144797227793147534112, 234286836046073638848),
   (24652931224347684480, 39889280643308112736),
   (3507470802748249248, 5675206973394545376),
   (412942485961298784, 668154977684257728),
   (39694231899793984, 64226616371186976),
   (3058208703141408, 4948285626373536),
   (183956814134208, 297648377731296),
   (8308599928320, 13443597082944),
   (264609588672, 428147308224),
   (5290285824, 8559862272),
   (49870656, 80692416),
   (0, 0),
   (0, 0),
   (0, 0)]

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem den_eq : den = mul N (mul (mul L4 L4) (mul L5 L5)) := by decide +kernel
theorem pw_eq : pw = sub (mul N (diff D)) (mul (diff N) D) := by decide +kernel
theorem pa_eq : pa = sub (mul A (diff den)) (mul (diff A) den) := by decide +kernel
theorem paa_eq : paa = sub (mul (add pa pa) (diff den)) (mul (diff pa) den) := by
  decide +kernel

theorem pw_pos : positive pw = true := by decide +kernel
theorem pa_pos : positive pa = true := by decide +kernel
theorem paa_pos : positive paa = true := by decide +kernel

end Golden.Fast.Uni
end PartEnvelopeRationalData

/- Golden.EnvelopeRational -/
section PartEnvelopeRational
/-! Signed derivative certificates for the rational profiles on (0,∞). -/

noncomputable section
open Filter Topology
namespace Golden.Fast
namespace Uni

theorem eval_N : eval N = nf := by
  funext x
  norm_num [N,eval,val,nf]
  ring

theorem eval_D : eval D = df := by
  funext x
  norm_num [D,eval,val,df]
  ring

theorem eval_A : eval A = na := by
  funext x
  norm_num [A,eval,val,na]
  ring

theorem eval_L4 (x : ℝ) : eval L4 x = x + phi^4 := by
  norm_num [L4,eval,val]
  rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, phi_sq]
  nlinarith [phi_sq]

theorem eval_L5 (x : ℝ) : eval L5 x = x + phi^5 := by
  norm_num [L5,eval,val]
  have h : phi^4 = 2+3*phi := by
    rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, phi_sq]
    nlinarith [phi_sq]
  rw [pow_succ, h]
  nlinarith [phi_sq]

theorem eval_den (x : ℝ) :
    eval den x = nf x * ((x+phi^4)^2 * (x+phi^5)^2) := by
  rw [den_eq]
  simp only [eval_mul,eval_N,eval_L4,eval_L5,pow_two]

theorem den_pos {z : ℝ} (hz : 0 < z) : 0 < eval den z := by
  rw [eval_den]
  have h := nf_pos hz
  have hφ := phi_pos
  positivity

theorem w_d {z : ℝ} (hz : 0 < z) :
    HasDerivAt w (-eval pw z / (df z)^2 / (phi+2)) z := by
  have hn := eval_diff N z
  have hd := eval_diff D z
  rw [eval_N] at hn
  rw [eval_D] at hd
  rw [pw_eq,eval_sub,eval_mul,eval_mul,eval_N,eval_D,neg_sub]
  exact (hn.div hd (df_pos hz).ne').div_const (phi+2)

theorem a_d {z : ℝ} (hz : 0 < z) :
    HasDerivAt a (-eval pa z / (eval den z)^2) z := by
  have hn := eval_diff A z
  rw [eval_A] at hn
  have hf : a = fun x => na x / eval den x := by
    funext x
    rw [eval_den,a,div_div]
  rw [hf,pa_eq,eval_sub,eval_mul,eval_mul,eval_A,neg_sub]
  exact hn.div (eval_diff den z) (den_pos hz).ne'

theorem a'_d {z : ℝ} (hz : 0 < z) :
    HasDerivAt a' (eval paa z / (eval den z)^3) z := by
  have hp := den_pos hz
  have h := (eval_diff pa z).neg.div ((eval_diff den z).pow 2) (pow_pos hp _).ne'
  have hlocal : a' =ᶠ[𝓝 z] (fun x => -eval pa x / (eval den x)^2) := by
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact (a_d hx).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ hlocal
  convert h using 1 <;> try rfl
  rw [paa_eq,eval_sub,eval_mul,eval_mul,eval_add]
  norm_num
  field_simp
  ring

end Uni

theorem hasDerivAt_w {z : ℝ} (hz : 0 < z) : HasDerivAt w (w' z) z :=
  (Uni.w_d hz).differentiableAt.hasDerivAt

theorem hasDerivAt_a {z : ℝ} (hz : 0 < z) : HasDerivAt a (a' z) z :=
  (Uni.a_d hz).differentiableAt.hasDerivAt

theorem hasDerivAt_a' {z : ℝ} (hz : 0 < z) : HasDerivAt a' (a'' z) z :=
  (Uni.a'_d hz).differentiableAt.hasDerivAt

theorem w'_neg {z : ℝ} (hz : 0 < z) : w' z < 0 := by
  rw [w', (Uni.w_d hz).deriv]
  exact div_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos (Uni.eval_pos Uni.pw_pos hz))
      (pow_pos (df_pos hz) 2)) (by linarith [phi_pos])

theorem a'_neg {z : ℝ} (hz : 0 < z) : a' z < 0 := by
  rw [a', (Uni.a_d hz).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Uni.eval_pos Uni.pa_pos hz))
    (pow_pos (Uni.den_pos hz) 2)

theorem a''_pos {z : ℝ} (hz : 0 < z) : 0 < a'' z := by
  rw [a'', (Uni.a'_d hz).deriv]
  exact div_pos (Uni.eval_pos Uni.paa_pos hz) (pow_pos (Uni.den_pos hz) 3)

end Golden.Fast
end
end PartEnvelopeRational

/- Golden.SweepRationalShift -/
section PartSweepRationalShift
noncomputable section
namespace Golden.Fast

private theorem exp_shift (t : ℝ) (i : ℕ) :
    Real.exp (t-i*ell) = Real.exp t / phi^i := by
  rw [Real.exp_sub, Real.exp_nat_mul, ell, Real.exp_log phi_pos]

theorem unit_shift_P (t : ℝ) (i : ℕ) :
    P (t-i*ell) = Real.exp t / (Real.exp t + phi^i) := by
  have hp := phi_pos
  rw [P, exp_shift]
  field_simp
  ring

theorem unit_shift_W (t : ℝ) (i : ℕ) :
    W (t-i*ell) = (Real.exp t * phi^i) / (Real.exp t + phi^i)^2 := by
  have hp := phi_pos
  rw [W, exp_shift]
  field_simp
  ring

theorem unit_shift_W' (t : ℝ) (i : ℕ) :
    W' (t-i*ell) =
      Real.exp t * phi^i * (phi^i - Real.exp t) / (Real.exp t + phi^i)^3 := by
  have hp := phi_pos
  rw [W', unit_shift_W, exp_shift]
  field_simp
  ring

theorem unit_w_plus (t : ℝ) (i : ℕ) :
    W (t-i*ell) + W' (t-i*ell) =
      2 * Real.exp t * (phi^i)^2 / (Real.exp t + phi^i)^3 := by
  have hp := phi_pos
  rw [unit_shift_W, unit_shift_W']
  field_simp
  ring

theorem unit_w_minus (t : ℝ) (i : ℕ) :
    W (t-i*ell) - W' (t-i*ell) =
      2 * (Real.exp t)^2 * phi^i / (Real.exp t + phi^i)^3 := by
  have hp := phi_pos
  rw [unit_shift_W, unit_shift_W']
  field_simp
  ring

theorem unit_pw (t : ℝ) (i : ℕ) :
    P (t-i*ell) - W (t-i*ell) = (Real.exp t)^2 / (Real.exp t + phi^i)^2 := by
  have hp := phi_pos
  rw [unit_shift_P, unit_shift_W]
  field_simp
  ring

theorem unit_pw3 (t : ℝ) (i : ℕ) :
    P (t-i*ell) - W (t-i*ell) =
      (Real.exp t)^2 * (Real.exp t + phi^i) / (Real.exp t + phi^i)^3 := by
  have hp := phi_pos
  rw [unit_pw]
  field_simp

theorem unit_p2 (t : ℝ) (i : ℕ) :
    P (t-i*ell) =
      Real.exp t * (Real.exp t + phi^i) / (Real.exp t + phi^i)^2 := by
  have hp := phi_pos
  rw [unit_shift_P]
  field_simp

private theorem scaled_div (t : ℝ) : (phi+2) * (t / (phi+2)) = t :=
  mul_div_cancel₀ _ (show (phi+2) ≠ 0 by linarith [phi_pos])

theorem unit_f_lin (t : ℝ) : (phi+2)*f t =
    -phi * (W (t-((1:ℕ):ℝ)*ell) + W' (t-((1:ℕ):ℝ)*ell)) +
    -phi * (W (t-((2:ℕ):ℝ)*ell) + W' (t-((2:ℕ):ℝ)*ell)) +
    (2*phi^3-phi) * (W (t-((3:ℕ):ℝ)*ell) + W' (t-((3:ℕ):ℝ)*ell)) := by
  rw [f, h, h', mul_add, scaled_div, scaled_div]
  norm_num
  ring

set_option maxHeartbeats 900000 in
theorem unit_A_lin (t : ℝ) : (phi+2)*A t =
    -mid * (-phi * (W (t-((1:ℕ):ℝ)*ell) - W' (t-((1:ℕ):ℝ)*ell)) +
    -phi * (W (t-((2:ℕ):ℝ)*ell) - W' (t-((2:ℕ):ℝ)*ell)) +
    (2*phi^3-phi) * (W (t-((3:ℕ):ℝ)*ell) - W' (t-((3:ℕ):ℝ)*ell))) +
    (P (t-((1:ℕ):ℝ)*ell) - W (t-((1:ℕ):ℝ)*ell)) +
    (P (t-((2:ℕ):ℝ)*ell) - W (t-((2:ℕ):ℝ)*ell)) -
    (P (t-((4:ℕ):ℝ)*ell) - W (t-((4:ℕ):ℝ)*ell)) -
    (P (t-((5:ℕ):ℝ)*ell) - W (t-((5:ℕ):ℝ)*ell)) := by
  unfold A j j' h h' L L'
  rw [mul_sub, mul_add, mul_add (phi+2) (-mid * _), mul_left_comm (phi+2) (-mid),
    mul_left_comm (phi+2) (-mid), scaled_div, scaled_div]
  simp only [mul_add, scaled_div]
  norm_num
  ring_nf

set_option maxHeartbeats 800000 in
theorem unit_B_lin (t : ℝ) : (phi+2)*B t =
    mid^2 * (-phi * W (t-((1:ℕ):ℝ)*ell) +
    -phi * W (t-((2:ℕ):ℝ)*ell) +
    (2*phi^3-phi) * W (t-((3:ℕ):ℝ)*ell)) +
    P (t-((1:ℕ):ℝ)*ell) - P (t-((2:ℕ):ℝ)*ell) -
    2*P (t-((3:ℕ):ℝ)*ell) +
    P (t-((4:ℕ):ℝ)*ell) + P (t-((5:ℕ):ℝ)*ell) := by
  unfold B k h L
  rw [mul_add, mul_left_comm (phi+2) (mid^2), scaled_div]
  simp only [mul_sub, scaled_div]
  norm_num
  ring_nf

end Golden.Fast
end
end PartSweepRationalShift

/- Golden.SweepRationalFactor -/
section PartSweepRationalFactor
noncomputable section
namespace Golden.Fast

/- Each identity is reduced by the defining polynomial of the golden ratio. -/
theorem unitPow11 (x : ℝ) :
    (x+phi^1)^1 = phi + x := by
  ring

theorem unitPow12 (x : ℝ) :
    (x+phi^1)^2 = (1 + 1*phi) + 2*phi*x + x^2 := by
  linear_combination (1) * phi_sq

theorem unitPow13 (x : ℝ) :
    (x+phi^1)^3 = (1 + 2*phi) + (3 + 3*phi)*x + 3*phi*x^2 + x^3 := by
  linear_combination (1 + 1*phi + 3*x) * phi_sq

theorem unitPow21 (x : ℝ) :
    (x+phi^2)^1 = (1 + 1*phi) + x := by
  linear_combination (1) * phi_sq

theorem unitPow22 (x : ℝ) :
    (x+phi^2)^2 = (2 + 3*phi) + (2 + 2*phi)*x + x^2 := by
  linear_combination (2 + 1*phi + 1*phi^2 + 2*x) * phi_sq

theorem unitPow23 (x : ℝ) :
    (x+phi^2)^3 = (5 + 8*phi) + (6 + 9*phi)*x + (3 + 3*phi)*x^2 + x^3 := by
  linear_combination (5 + 3*phi + 2*phi^2 + 1*phi^3 + 1*phi^4 + 6*x + 3*x*phi + 3*x*phi^2 + 3*x^2) * phi_sq

theorem unitPow31 (x : ℝ) :
    (x+phi^3)^1 = (1 + 2*phi) + x := by
  linear_combination (1 + 1*phi) * phi_sq

theorem unitPow32 (x : ℝ) :
    (x+phi^3)^2 = (5 + 8*phi) + (2 + 4*phi)*x + x^2 := by
  linear_combination (5 + 3*phi + 2*phi^2 + 1*phi^3 + 1*phi^4 + 2*x + 2*x*phi) * phi_sq

theorem unitPow33 (x : ℝ) :
    (x+phi^3)^3 = (21 + 34*phi) + (15 + 24*phi)*x + (3 + 6*phi)*x^2 + x^3 := by
  linear_combination (21 + 13*phi + 8*phi^2 + 5*phi^3 + 3*phi^4 + 2*phi^5 + 1*phi^6 + 1*phi^7 + 15*x + 9*x*phi + 6*x*phi^2 + 3*x*phi^3 + 3*x*phi^4 + 3*x^2 + 3*x^2*phi) * phi_sq

theorem unitPow41 (x : ℝ) :
    (x+phi^4)^1 = (2 + 3*phi) + x := by
  linear_combination (2 + 1*phi + 1*phi^2) * phi_sq

theorem unitPow42 (x : ℝ) :
    (x+phi^4)^2 = (13 + 21*phi) + (4 + 6*phi)*x + x^2 := by
  linear_combination (13 + 8*phi + 5*phi^2 + 3*phi^3 + 2*phi^4 + 1*phi^5 + 1*phi^6 + 4*x + 2*x*phi + 2*x*phi^2) * phi_sq

theorem unitPow51 (x : ℝ) :
    (x+phi^5)^1 = (3 + 5*phi) + x := by
  linear_combination (3 + 2*phi + 1*phi^2 + 1*phi^3) * phi_sq

theorem unitPow52 (x : ℝ) :
    (x+phi^5)^2 = (34 + 55*phi) + (6 + 10*phi)*x + x^2 := by
  linear_combination (34 + 21*phi + 13*phi^2 + 8*phi^3 + 5*phi^4 + 3*phi^5 + 2*phi^6 + 1*phi^7 + 1*phi^8 + 6*x + 4*x*phi + 2*x*phi^2 + 2*x*phi^3) * phi_sq

set_option maxHeartbeats 1400000 in
theorem unit_pair_sq (x : ℝ) :
    (x+phi^4)^2 * (x+phi^5)^2 = (1597 + 2584*phi) + (754 + 1220*phi)*x + (131 + 212*phi)*x^2 + (10 + 16*phi)*x^3 + x^4 := by
  rw [unitPow42, unitPow52]
  linear_combination (1155 + 540*x + 60*x^2) * phi_sq

set_option maxHeartbeats 3500000 in
theorem da_factor (x : ℝ) : da x = df x * ((x+phi^4)^2 * (x+phi^5)^2) := by
  rw [unit_pair_sq]
  unfold da df
  symm
  linear_combination (6677056 + 27912368*x + 52300184*x^2 + 58093848*x^3 + 42633952*x^4 + 21804880*x^5 + 7984096*x^6 + 2115040*x^7 + 405592*x^8 + 54152*x^9 + 4560*x^10 + 192*x^11) * phi_sq

end Golden.Fast
end
end PartSweepRationalFactor

/- Golden.SweepRationalCertF -/
section PartSweepRationalCertF
noncomputable section
namespace Golden.Fast

private def quotF1 (x : ℝ) : ℝ :=
  (377 + 610*phi) +
  (699 + 1131*phi)*x +
  (534 + 864*phi)*x^2 +
  (215 + 348*phi)*x^3 +
  (48 + 78*phi)*x^4 +
  (6 + 9*phi)*x^5 +
  x^6

set_option maxHeartbeats 3500000 in
private theorem quotF1_eq (x : ℝ) :
    quotF1 x * (x+phi^1)^3 = df x := by
  rw [unitPow13]
  unfold quotF1 df
  linear_combination (1220 + 4092*x + 6951*x^2 + 6681*x^3 + 3792*x^4 + 1296*x^5 + 261*x^6 + 27*x^7) * phi_sq

private def quotF2 (x : ℝ) : ℝ :=
  (89 + 144*phi) +
  (228 + 369*phi)*x +
  (234 + 378*phi)*x^2 +
  (121 + 198*phi)*x^3 +
  (36 + 54*phi)*x^4 +
  (3 + 9*phi)*x^5 +
  x^6

set_option maxHeartbeats 3500000 in
private theorem quotF2_eq (x : ℝ) :
    quotF2 x * (x+phi^2)^3 = df x := by
  rw [unitPow23]
  unfold quotF2 df
  linear_combination (1152 + 4248*x + 6777*x^2 + 6093*x^3 + 3348*x^4 + 1152*x^5 + 243*x^6 + 27*x^7) * phi_sq

private def quotF3 (x : ℝ) : ℝ :=
  (21 + 34*phi) +
  (63 + 102*phi)*x +
  (78 + 126*phi)*x^2 +
  (51 + 82*phi)*x^3 +
  (18 + 30*phi)*x^4 +
  (3 + 6*phi)*x^5 +
  x^6

set_option maxHeartbeats 3500000 in
private theorem quotF3_eq (x : ℝ) :
    quotF3 x * (x+phi^3)^3 = df x := by
  rw [unitPow33]
  unfold quotF3 df
  linear_combination (1156 + 4284*x + 6936*x^2 + 6424*x^3 + 3744*x^4 + 1416*x^5 + 324*x^6 + 36*x^7) * phi_sq

set_option maxHeartbeats 3500000 in
private theorem numF_eq (x : ℝ) :
    ((-2 + -4*phi)) * quotF1 x +
    ((-6 + -10*phi)) * quotF2 x +
    ((68 + 110*phi)) * quotF3 x = x*nf x := by
  unfold quotF1 quotF2 quotF3 nf
  linear_combination (-140 + 3006*x + 6624*x^2 + 5648*x^3 + 2448*x^4 + 534*x^5) * phi_sq

theorem rationalF_eq {x : ℝ} (hx : 0 < x) :
    (((-2 + -4*phi)) / (x+phi^1)^3 +
    ((-6 + -10*phi)) / (x+phi^2)^3 +
    ((68 + 110*phi)) / (x+phi^3)^3) * df x = x*nf x := by
  have hp := phi_pos
  rw [← numF_eq]
  rw [add_mul, add_mul]
  apply congrArg₂ (· + ·)
  apply congrArg₂ (· + ·)
  · rw [← quotF1_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotF2_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotF3_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]

end Golden.Fast
end
end PartSweepRationalCertF

/- Golden.SweepRationalCertA -/
section PartSweepRationalCertA
noncomputable section
namespace Golden.Fast

private def quotA1 (x : ℝ) : ℝ :=
  (2178309 + 3524578*phi) +
  (5067265 + 8199007*phi)*x +
  (5170947 + 8366768*phi)*x^2 +
  (3044174 + 4925577*phi)*x^3 +
  (1143463 + 1850162*phi)*x^4 +
  (285994 + 462748*phi)*x^5 +
  (48177 + 77952*phi)*x^6 +
  (5391 + 8723*phi)*x^7 +
  (383 + 620*phi)*x^8 +
  (16 + 25*phi)*x^9 +
  x^10

set_option maxHeartbeats 3500000 in
private theorem quotA1_eq (x : ℝ) :
    quotA1 x * (x+phi^1)^3 = da x := by
  rw [unitPow13]
  unfold quotA1 da
  linear_combination (7049156 + 26971748*x + 51904291*x^2 + 59548479*x^3 + 43577359*x^4 + 21252713*x^5 + 7094634*x^6 + 1639546*x^7 + 261265*x^8 + 28079*x^9 + 1935*x^10 + 75*x^11) * phi_sq

private def quotA2 (x : ℝ) : ℝ :=
  (514229 + 832040*phi) +
  (1560398 + 2524777*phi)*x +
  (2014729 + 3259900*phi)*x^2 +
  (1453755 + 2352225*phi)*x^3 +
  (648885 + 1049918*phi)*x^4 +
  (187514 + 303404*phi)*x^5 +
  (35615 + 57626*phi)*x^6 +
  (4400 + 7121*phi)*x^7 +
  (341 + 548*phi)*x^8 +
  (13 + 25*phi)*x^9 +
  x^10

set_option maxHeartbeats 3500000 in
private theorem quotA2_eq (x : ℝ) :
    quotA2 x * (x+phi^2)^3 = da x := by
  rw [unitPow23]
  unfold quotA2 da
  linear_combination (6656320 + 27686576*x + 51298313*x^2 + 55731231*x^3 + 39349069*x^4 + 18933169*x^5 + 6341398*x^6 + 1485814*x^7 + 241351*x^8 + 26495*x^9 + 1869*x^10 + 75*x^11) * phi_sq

private def quotA3 (x : ℝ) : ℝ :=
  (121393 + 196418*phi) +
  (421493 + 681990*phi)*x +
  (632051 + 1022680*phi)*x^2 +
  (536498 + 868072*phi)*x^3 +
  (283973 + 459478*phi)*x^4 +
  (97391 + 157582*phi)*x^5 +
  (21797 + 35268*phi)*x^6 +
  (3130 + 5064*phi)*x^7 +
  (275 + 446*phi)*x^8 +
  (13 + 22*phi)*x^9 +
  x^10

set_option maxHeartbeats 3500000 in
private theorem quotA3_eq (x : ℝ) :
    quotA3 x * (x+phi^3)^3 = da x := by
  rw [unitPow33]
  unfold quotA3 da
  linear_combination (6678212 + 27901692*x + 52317388*x^2 + 58150708*x^3 + 42592060*x^4 + 21593692*x^5 + 7737948*x^6 + 1964100*x^7 + 348308*x^8 + 41836*x^9 + 3204*x^10 + 132*x^11) * phi_sq

private def quotA4 (x : ℝ) : ℝ :=
  (196418 + 317811*phi) +
  (763780 + 1235822*phi)*x +
  (1311457 + 2121982*phi)*x^2 +
  (1310004 + 2119631*phi)*x^3 +
  (844028 + 1365666*phi)*x^4 +
  (367399 + 594464*phi)*x^5 +
  (109934 + 177877*phi)*x^6 +
  (22532 + 36458*phi)*x^7 +
  (3087 + 4994*phi)*x^8 +
  (268 + 433*phi)*x^9 +
  (12 + 22*phi)*x^10 +
  x^11

set_option maxHeartbeats 3500000 in
private theorem quotA4_eq (x : ℝ) :
    quotA4 x * (x+phi^4)^2 = da x := by
  rw [unitPow42]
  unfold quotA4 da
  linear_combination (6674031 + 27859128*x + 51976554*x^2 + 57244143*x^3 + 41396772*x^4 + 20677740*x^5 + 7302201*x^6 + 1832880*x^7 + 323622*x^8 + 39057*x^9 + 3060*x^10 + 132*x^11) * phi_sq

private def quotA5 (x : ℝ) : ℝ :=
  (75025 + 121393*phi) +
  (300100 + 485572*phi)*x +
  (532927 + 862294*phi)*x^2 +
  (554209 + 896729*phi)*x^3 +
  (374782 + 606410*phi)*x^4 +
  (172963 + 279860*phi)*x^5 +
  (55563 + 89903*phi)*x^6 +
  (12420 + 20096*phi)*x^7 +
  (1893 + 3062*phi)*x^8 +
  (187 + 303*phi)*x^9 +
  (10 + 18*phi)*x^10 +
  x^11

set_option maxHeartbeats 3500000 in
private theorem quotA5_eq (x : ℝ) :
    quotA5 x * (x+phi^5)^2 = da x := by
  rw [unitPow52]
  unfold quotA5 da
  linear_combination (6676615 + 27920390*x + 52281890*x^2 + 57943035*x^3 + 42319840*x^4 + 21456400*x^5 + 7743265*x^6 + 2004310*x^7 + 369370*x^8 + 47285*x^9 + 4020*x^10 + 180*x^11) * phi_sq

set_option maxHeartbeats 3500000 in
private theorem numA_eq (x : ℝ) :
    (3*phi + x) * quotA1 x +
    ((3 + 3*phi) + x) * quotA2 x +
    ((-10 + -16*phi)) * quotA3 x +
    (-1) * quotA4 x +
    (-1) * quotA5 x = na x := by
  unfold quotA1 quotA2 quotA3 quotA4 quotA5 na
  linear_combination (9927166 + 21259512*x + 18517124*x^2 + 7944254*x^3 + 1348592*x^4 + -222856*x^5 + -157554*x^6 + -33492*x^7 + -3632*x^8 + -202*x^9) * phi_sq

theorem rationalA_eq {x : ℝ} (hx : 0 < x) :
    ((3*phi + x) / (x+phi^1)^3 +
    ((3 + 3*phi) + x) / (x+phi^2)^3 +
    ((-10 + -16*phi)) / (x+phi^3)^3 +
    (-1) / (x+phi^4)^2 +
    (-1) / (x+phi^5)^2) * da x = na x := by
  have hp := phi_pos
  rw [← numA_eq]
  rw [add_mul, add_mul, add_mul, add_mul]
  apply congrArg₂ (· + ·)
  apply congrArg₂ (· + ·)
  apply congrArg₂ (· + ·)
  apply congrArg₂ (· + ·)
  · rw [← quotA1_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotA2_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotA3_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotA4_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotA5_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]

end Golden.Fast
end
end PartSweepRationalCertA

/- Golden.SweepRationalCertB -/
section PartSweepRationalCertB
noncomputable section
namespace Golden.Fast

private def quotB1 (x : ℝ) : ℝ :=
  (2584 + 4181*phi) +
  (3804 + 6155*phi)*x +
  (2241 + 3626*phi)*x^2 +
  (673 + 1089*phi)*x^3 +
  (108 + 175*phi)*x^4 +
  (9 + 14*phi)*x^5 +
  x^6

set_option maxHeartbeats 3500000 in
private theorem quotB1_eq (x : ℝ) :
    quotB1 x * (x+phi^1)^2 = db x := by
  rw [unitPow12]
  unfold quotB1 db
  linear_combination (4181 + 14517*x + 15936*x^2 + 8341*x^3 + 2353*x^4 + 364*x^5 + 28*x^6) * phi_sq

private def quotB2 (x : ℝ) : ℝ :=
  (987 + 1597*phi) +
  (1919 + 3105*phi)*x +
  (1419 + 2296*phi)*x^2 +
  (506 + 819*phi)*x^3 +
  (93 + 149*phi)*x^4 +
  (7 + 14*phi)*x^5 +
  x^6

set_option maxHeartbeats 3500000 in
private theorem quotB2_eq (x : ℝ) :
    quotB2 x * (x+phi^2)^2 = db x := by
  rw [unitPow22]
  unfold quotB2 db
  linear_combination (4791 + 12509*x + 13098*x^2 + 7049*x^3 + 2085*x^4 + 340*x^5 + 28*x^6) * phi_sq

private def quotB3 (x : ℝ) : ℝ :=
  (377 + 610*phi) +
  (843 + 1364*phi)*x +
  (738 + 1194*phi)*x^2 +
  (319 + 516*phi)*x^3 +
  (70 + 114*phi)*x^4 +
  (7 + 12*phi)*x^5 +
  x^6

set_option maxHeartbeats 3500000 in
private theorem quotB3_eq (x : ℝ) :
    quotB3 x * (x+phi^3)^2 = db x := by
  rw [unitPow32]
  unfold quotB3 db
  linear_combination (4880 + 13352*x + 15008*x^2 + 8904*x^3 + 2976*x^4 + 552*x^5 + 48*x^6) * phi_sq

private def quotB4 (x : ℝ) : ℝ :=
  (987 + 1597*phi) +
  (2529 + 4092*phi)*x +
  (2660 + 4304*phi)*x^2 +
  (1482 + 2398*phi)*x^3 +
  (470 + 760*phi)*x^4 +
  (84 + 136*phi)*x^5 +
  (7 + 13*phi)*x^6 +
  x^7

set_option maxHeartbeats 3500000 in
private theorem quotB4_eq (x : ℝ) :
    quotB4 x * (x+phi^4)^1 = db x := by
  rw [unitPow41]
  unfold quotB4 db
  linear_combination (4791 + 12276*x + 12912*x^2 + 7194*x^3 + 2280*x^4 + 408*x^5 + 39*x^6) * phi_sq

private def quotB5 (x : ℝ) : ℝ :=
  (610 + 987*phi) +
  (1597 + 2584*phi)*x +
  (1728 + 2796*phi)*x^2 +
  (1000 + 1618*phi)*x^3 +
  (334 + 540*phi)*x^4 +
  (64 + 104*phi)*x^5 +
  (6 + 11*phi)*x^6 +
  x^7

set_option maxHeartbeats 3500000 in
private theorem quotB5_eq (x : ℝ) :
    quotB5 x * (x+phi^5)^1 = db x := by
  rw [unitPow51]
  unfold quotB5 db
  linear_combination (4935 + 12920*x + 13980*x^2 + 8090*x^3 + 2700*x^4 + 520*x^5 + 55*x^6) * phi_sq

set_option maxHeartbeats 3500000 in
private theorem numB_eq (x : ℝ) :
    ((-1 + 1*phi) + x) * quotB1 x +
    ((-1 + -2*phi) + -1*x) * quotB2 x +
    ((1 + 1*phi) + -2*x) * quotB3 x +
    (1) * quotB4 x +
    (1) * quotB5 x = x*nb x := by
  unfold quotB1 quotB2 quotB3 quotB4 quotB5 nb
  linear_combination (1597 + 1309*x + 228*x^2 + -33*x^3 + -9*x^4 + -2*x^5) * phi_sq

theorem rationalB_eq {x : ℝ} (hx : 0 < x) :
    (((-1 + 1*phi) + x) / (x+phi^1)^2 +
    ((-1 + -2*phi) + -1*x) / (x+phi^2)^2 +
    ((1 + 1*phi) + -2*x) / (x+phi^3)^2 +
    (1) / (x+phi^4)^1 +
    (1) / (x+phi^5)^1) * db x = x*nb x := by
  have hp := phi_pos
  rw [← numB_eq]
  rw [add_mul, add_mul, add_mul, add_mul]
  apply congrArg₂ (· + ·)
  apply congrArg₂ (· + ·)
  apply congrArg₂ (· + ·)
  apply congrArg₂ (· + ·)
  · rw [← quotB1_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotB2_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotB3_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotB4_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  · rw [← quotB5_eq, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]

end Golden.Fast
end
end PartSweepRationalCertB

/- Golden.SweepRationalTranslate -/
section PartSweepRationalTranslate
/-! Exact rational forms on the scale x = exp t. -/

noncomputable section
namespace Golden.Fast

set_option maxHeartbeats 2200000 in
theorem f_rat (t : ℝ) : (phi+2)*f t*df (Real.exp t) =
    (Real.exp t)^2 * nf (Real.exp t) := by
  have he : (phi+2)*f t = Real.exp t *
      (((-2 + -4*phi)) / ((Real.exp t)+phi^1)^3 +
        ((-6 + -10*phi)) / ((Real.exp t)+phi^2)^3 +
        ((68 + 110*phi)) / ((Real.exp t)+phi^3)^3) := by
    rw [unit_f_lin, unit_w_plus, unit_w_plus, unit_w_plus]
    set x := Real.exp t
    linear_combination (x * ((-2 + -2*phi) / (x + phi^1)^3 +
       (-6 + -4*phi + -2*phi^2 + -2*phi^3) / (x + phi^2)^3 +
       (68 + 42*phi + 26*phi^2 + 16*phi^3 + 10*phi^4 + 6*phi^5 + 4*phi^6 + 4*phi^7) / (x + phi^3)^3)) * phi_sq
  rw [he, mul_assoc, rationalF_eq (Real.exp_pos _)]
  ring

set_option maxHeartbeats 2200000 in
theorem A_rat (t : ℝ) : (phi+2)*A t*da (Real.exp t) =
    (Real.exp t)^2 * na (Real.exp t) := by
  have he : (phi+2)*A t = Real.exp t^2 *
      ((3*phi + (Real.exp t)) / ((Real.exp t)+phi^1)^3 +
        ((3 + 3*phi) + (Real.exp t)) / ((Real.exp t)+phi^2)^3 +
        ((-10 + -16*phi)) / ((Real.exp t)+phi^3)^3 +
        (-1) / ((Real.exp t)+phi^4)^2 +
        (-1) / ((Real.exp t)+phi^5)^2) := by
    rw [unit_A_lin, unit_w_minus, unit_w_minus, unit_w_minus, unit_pw3, unit_pw3,
      unit_pw, unit_pw, mid_eq]
    set x := Real.exp t
    linear_combination (x^2 * ((2*phi) / (x + phi^1)^3 +
       (3 + 2*phi^2) / (x + phi^2)^3 +
       (-10 + -6*phi + -4*phi^2 + -2*phi^3 + -4*phi^5) / (x + phi^3)^3)) * phi_sq
  rw [he, mul_assoc, rationalA_eq (Real.exp_pos _)]

set_option maxHeartbeats 2200000 in
theorem B_rat (t : ℝ) : (phi+2)*B t*db (Real.exp t) =
    (Real.exp t)^2 * nb (Real.exp t) := by
  have he : (phi+2)*B t = Real.exp t *
      (((-1 + 1*phi) + (Real.exp t)) / ((Real.exp t)+phi^1)^2 +
        ((-1 + -2*phi) + -1*(Real.exp t)) / ((Real.exp t)+phi^2)^2 +
        ((1 + 1*phi) + -2*(Real.exp t)) / ((Real.exp t)+phi^3)^2 +
        (1) / ((Real.exp t)+phi^4)^1 +
        (1) / ((Real.exp t)+phi^5)^1) := by
    rw [unit_B_lin, unit_shift_W, unit_shift_W, unit_shift_W, unit_p2, unit_p2,
      unit_p2, unit_shift_P, unit_shift_P, mid_eq]
    set x := Real.exp t
    linear_combination (x * ((-1 + 1*phi + -1*phi^2) / (x + phi^1)^2 +
       (-1 + -1*phi + 1*phi^2 + -1*phi^3) / (x + phi^2)^2 +
       (1 + 1*phi^2 + 1*phi^3 + 1*phi^4 + -2*phi^5 + 2*phi^6) / (x + phi^3)^2)) * phi_sq
  rw [he, mul_assoc, rationalB_eq (Real.exp_pos _)]
  ring

theorem f_pos (t : ℝ) : 0 < f t := by
  have hp := Real.exp_pos t
  have h : 0 < (phi+2)*f t*df (Real.exp t) := by
    rw [f_rat]
    exact mul_pos (pow_pos hp _) (nf_pos hp)
  exact pos_of_mul_pos_right (pos_of_mul_pos_left h (df_pos hp).le)
    (by linarith [phi_pos])

theorem B_pos (t : ℝ) : 0 < B t := by
  have hp := Real.exp_pos t
  have h : 0 < (phi+2)*B t*db (Real.exp t) := by
    rw [B_rat]
    exact mul_pos (pow_pos hp _) (nb_pos hp)
  exact pos_of_mul_pos_right (pos_of_mul_pos_left h (db_pos hp).le)
    (by linarith [phi_pos])

end Golden.Fast
end
end PartSweepRationalTranslate

/- Golden.CoerciveCriticalFast -/
section PartCoerciveCriticalFast
noncomputable section
namespace Golden.Fast

theorem axis_inputs : AxisInputs where
  f_rat := f_rat
  A_rat := A_rat
  da_factor := da_factor
  B_pos := B_pos
  wd := fun _ hz => hasDerivAt_w hz
  ad := fun _ hz => hasDerivAt_a hz
  aad := fun _ hz => hasDerivAt_a' hz
  wn := fun _ hz => w'_neg hz
  an := fun _ hz => a'_neg hz
  ap := fun _ hz => a''_pos hz

/-- Uniform comparison with the two extremal choices of split. -/
theorem off_axis_max (t r p q : ℝ) (hr : 0 < r) (hp : r ≤ p)
    (hq : r ≤ q) (hs : p+q=1+r) :
    C t r - C t p - C t q - E t r ≤
      max (C t r - 2*C t ((1+r)/2) - E t r) (-E t r) :=
  Scaled.shape_max axis_inputs t r p q hr hp hq hs

/-- It suffices to test the symmetric split at the same overlap r. -/
theorem off_axis (t : ℝ) {r p q : ℝ} (hr : 0 < r) (hp : r ≤ p)
    (hq : r ≤ q) (hs : p+q=1+r) (hmid : C t r - 2*C t ((1+r)/2) - E t r ≤ 0) :
    C t r - C t p - C t q - E t r ≤ 0 :=
  Scaled.shape axis_inputs t hr hp hq hs hmid

end Golden.Fast
end
end PartCoerciveCriticalFast

/- Golden.Sweep -/
section PartSweep
noncomputable section
open scoped Classical
namespace Golden.Sweep

abbrev Edge := Pt × Pt

def w (e : Edge) : ℝ := e.2.1 - e.1.1
def lo (e : Edge) : ℝ := min e.1.2 e.2.2
def hi (e : Edge) : ℝ := max e.1.2 e.2.2
def v (e : Edge) : ℝ := hi e - lo e

def between (e : Edge) (z : Pt) : Prop := e.1.1 < z.1 ∧ z.1 < e.2.1

def EdgeOK (P : Finset Pt) (e : Edge) : Prop :=
  e.1.1 < e.2.1 ∧ ∀ z ∈ P, between e z → z.2 < lo e ∨ hi e < z.2

def edges (P : Finset Pt) : Finset Edge := (P ×ˢ P).filter (EdgeOK P)

def lowers (P : Finset Pt) (e : Edge) : Finset ℝ :=
  insert 0 ((P.filter (fun z => between e z ∧ z.2 < lo e)).image Prod.snd)

def uppers (P : Finset Pt) (e : Edge) : Finset ℝ :=
  insert 1 ((P.filter (fun z => between e z ∧ hi e < z.2)).image Prod.snd)

def bot (P : Finset Pt) (e : Edge) : ℝ :=
  (lowers P e).max' ⟨0, Finset.mem_insert_self _ _⟩

def top (P : Finset Pt) (e : Edge) : ℝ :=
  (uppers P e).min' ⟨1, Finset.mem_insert_self _ _⟩

def D (P : Finset Pt) (e : Edge) : ℝ := lo e - bot P e
def U (P : Finset Pt) (e : Edge) : ℝ := top P e - hi e
def H (P : Finset Pt) (e : Edge) : ℝ := top P e - bot P e
def T (P : Finset Pt) (e : Edge) (s : ℝ) : ℝ :=
  max 0 (min (min (D P e) (U P e)) (min (s - v e) (H P e - s)))

def active (P : Finset Pt) (s : ℝ) : Finset Edge :=
  (edges P).filter fun e => v e < s ∧ s < H P e

def left (P : Finset Pt) (e : Edge) (s : ℝ) : ℝ := max (bot P e) (hi e - s)
def right (P : Finset Pt) (e : Edge) (s : ℝ) : ℝ := min (lo e) (top P e - s)

def strip (P : Finset Pt) (η s : ℝ) : Finset Pt :=
  P.filter fun z => η < z.2 ∧ z.2 ≤ η + s

def Adj (Q : Finset Pt) (e : Edge) : Prop :=
  e.1 ∈ Q ∧ e.2 ∈ Q ∧ e.1.1 < e.2.1 ∧ ∀ z ∈ Q, ¬ between e z

def gaps (Q : Finset Pt) : Finset Edge := (Q ×ˢ Q).filter (Adj Q)

end Golden.Sweep
end

noncomputable section
open scoped Classical
namespace Golden

variable {P : Finset Pt}

theorem area_le_disp {l r b t : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) (hb : 0 ≤ b) (hbt : b < t) (ht : t ≤ 1)
    (h : Vacant P l r b t) : (r - l) * (t - b) ≤ disp P := by
  apply le_csSup _ (show (r - l) * (t - b) ∈ areas P from
    ⟨l, r, b, t, hl, hlr, hr, hb, hbt, ht, h, rfl⟩)
  refine ⟨1, ?_⟩
  rintro a ⟨l', r', b', t', hl', hlr', hr', hb', hbt', ht', _, rfl⟩
  exact (mul_le_mul (show r' - l' ≤ 1 by linarith) (show t' - b' ≤ 1 by linarith)
    (sub_nonneg.mpr hbt'.le) zero_le_one).trans (by simp)

namespace Sweep

variable {e f : Edge} {s η : ℝ} {z : Pt}

theorem mem_edges : e ∈ edges P ↔ e.1 ∈ P ∧ e.2 ∈ P ∧ EdgeOK P e := by
  simp only [edges, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem mem_strip : z ∈ strip P η s ↔ z ∈ P ∧ η < z.2 ∧ z.2 ≤ η + s :=
  Finset.mem_filter

theorem mem_gaps : e ∈ gaps P ↔ Adj P e := by
  rw [gaps, Finset.mem_filter, Finset.mem_product]
  exact ⟨And.right, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩

theorem bot_spec (P : Finset Pt) (e : Edge) :
    bot P e = 0 ∨ ∃ z ∈ P, between e z ∧ z.2 < lo e ∧ z.2 = bot P e := by
  have h : bot P e ∈ lowers P e := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl h
  obtain ⟨z,hz,hy⟩ := Finset.mem_image.mp h
  obtain ⟨hz,hx,hl⟩ := Finset.mem_filter.mp hz
  exact Or.inr ⟨z,hz,hx,hl,hy⟩

theorem top_spec (P : Finset Pt) (e : Edge) :
    top P e = 1 ∨ ∃ z ∈ P, between e z ∧ hi e < z.2 ∧ z.2 = top P e := by
  have h : top P e ∈ uppers P e := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl h
  obtain ⟨z,hz,hy⟩ := Finset.mem_image.mp h
  obtain ⟨hz,hx,hl⟩ := Finset.mem_filter.mp hz
  exact Or.inr ⟨z,hz,hx,hl,hy⟩

theorem bot_nonneg (P : Finset Pt) (e : Edge) : 0 ≤ bot P e :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem top_le (P : Finset Pt) (e : Edge) : top P e ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem below_le_bot (hz : z ∈ P) (hx : between e z) (hy : z.2 < lo e) :
    z.2 ≤ bot P e := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd
    (Finset.mem_filter.mpr ⟨hz, hx, hy⟩))

theorem top_le_above (hz : z ∈ P) (hx : between e z) (hy : hi e < z.2) :
    top P e ≤ z.2 := by
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd
    (Finset.mem_filter.mpr ⟨hz, hx, hy⟩))

theorem outside (he : e ∈ edges P) (hz : z ∈ P) (hx : between e z) :
    z.2 ≤ bot P e ∨ top P e ≤ z.2 :=
  ((mem_edges.mp he).2.2.2 z hz hx).imp (below_le_bot hz hx) (top_le_above hz hx)

theorem edge_bounds (hP : Generic P) (he : e ∈ edges P) :
    0 < w e ∧ 0 < v e ∧ 0 < D P e ∧ 0 < U P e ∧ H P e = v e + D P e + U P e ∧
      H P e ≤ 1 ∧ w e * H P e ≤ disp P := by
  obtain ⟨ha,hb,hx,_⟩ := mem_edges.mp he
  obtain ⟨ha₀,_,ha₁,ha₂⟩ := hP.1 _ ha
  obtain ⟨_,hb₀,hb₁,hb₂⟩ := hP.1 _ hb
  have hne : e.1.2 ≠ e.2.2 := fun h =>
    hx.ne (congrArg Prod.fst (hP.2.2 _ ha _ hb h))
  have hlh : lo e < hi e := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le h (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le h (le_max_left _ _))
  have hd : bot P e < lo e := by
    rcases bot_spec P e with h | ⟨z,_,_,hy,h⟩
    · rw [h]; exact lt_min ha₁ hb₁
    · exact h ▸ hy
  have hu : hi e < top P e := by
    rcases top_spec P e with h | ⟨z,_,_,hy,h⟩
    · rw [h]; exact max_lt ha₂ hb₂
    · exact h ▸ hy
  refine ⟨sub_pos.mpr hx, sub_pos.mpr hlh, sub_pos.mpr hd, sub_pos.mpr hu, ?_, ?_, ?_⟩
  · unfold H v D U; ring
  · unfold H; linarith [top_le P e, bot_nonneg P e]
  · apply area_le_disp ha₀.le hx hb₀.le (bot_nonneg P e) (hd.trans (hlh.trans hu)) (top_le P e)
    intro z hz h₁ h₂ h₃ h₄
    exact (outside he hz ⟨h₁, h₂⟩).elim (not_le.mpr h₃) (not_le.mpr h₄)

end Sweep
end Golden
end

noncomputable section
open scoped Classical
namespace Golden.Sweep
variable {P Q : Finset Pt} {e f : Edge} {s η : ℝ} {z : Pt}

theorem T_eq (P : Finset Pt) (e : Edge) (s : ℝ) :
    T P e s = max 0 (right P e s - left P e s) := by
  unfold T D U v H right left
  rw [← min_sub_sub_left, ← min_sub_sub_right, ← min_sub_sub_right,
    show top P e - s - bot P e = top P e - bot P e - s by ring,
    show lo e - (hi e - s) = s - (hi e - lo e) by ring,
    show top P e - s - (hi e - s) = top P e - hi e by ring]
  simp only [min_left_comm, min_comm]

theorem adj_of_interval (he : e ∈ edges P)
    (hl : left P e s ≤ η) (hr : η < right P e s) : Adj (strip P η s) e := by
  obtain ⟨ha,hb,hx,_⟩ := mem_edges.mp he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hl
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr
  obtain ⟨hu,hv⟩ := max_le_iff.mp (sub_le_iff_le_add.mp h₂ : hi e ≤ η + s)
  obtain ⟨hw,hy⟩ := lt_min_iff.mp h₃
  refine ⟨mem_strip.mpr ⟨ha,hw,hu⟩,mem_strip.mpr ⟨hb,hy,hv⟩,hx,?_⟩
  intro z hz hzx
  obtain ⟨hz,hz₁,hz₂⟩ := mem_strip.mp hz
  rcases outside he hz hzx with h | h <;> linarith

theorem interval_of_adj (hη : 0 ≤ η) (hη' : η < 1 - s)
    (hadj : Adj (strip P η s) e) :
    e ∈ edges P ∧ left P e s ≤ η ∧ η < right P e s := by
  obtain ⟨ha,hb,hx,hgap⟩ := hadj
  obtain ⟨ha,ha₁,ha₂⟩ := mem_strip.mp ha
  obtain ⟨hb,hb₁,hb₂⟩ := mem_strip.mp hb
  have hlow : η < lo e := lt_min ha₁ hb₁
  have hhigh : hi e ≤ η + s := max_le ha₂ hb₂
  have hzout : ∀ z ∈ P, between e z → z.2 ≤ η ∨ η + s < z.2 := by
    intro z hz hzx
    rcases le_or_gt z.2 η with h | h
    · exact Or.inl h
    exact Or.inr (lt_of_not_ge fun h' => hgap z (mem_strip.mpr ⟨hz,h,h'⟩) hzx)
  refine ⟨mem_edges.mpr ⟨ha,hb,hx,?_⟩, max_le ?_ (sub_le_iff_le_add.mpr hhigh),
    lt_min hlow ?_⟩
  · intro z hz hzx
    exact (hzout z hz hzx).imp (fun h => h.trans_lt hlow) (fun h => hhigh.trans_lt h)
  · rcases bot_spec P e with h | ⟨z,hz,hzx,hy,h⟩
    · exact h.le.trans hη
    rw [← h]
    exact (hzout z hz hzx).resolve_right (not_lt.mpr
      ((hy.le.trans (min_le_left _ _)).trans ha₂))
  · rcases top_spec P e with h | ⟨z,hz,hzx,hy,h⟩
    · rwa [h]
    rw [← h]
    exact lt_sub_iff_add_lt.mpr ((hzout z hz hzx).resolve_left
      (not_le.mpr (ha₁.trans ((le_max_left _ _).trans_lt hy))))

theorem interval_in_range (hl : left P e s ≤ η) (hr : η < right P e s) :
    0 ≤ η ∧ η < 1 - s := by
  have h₁ := (max_le_iff.mp hl).1
  have h₂ := (lt_min_iff.mp hr).2
  exact ⟨(bot_nonneg P e).trans h₁,h₂.trans_le (sub_le_sub_right (top_le P e) s)⟩

end Golden.Sweep
end
end PartSweep

/- Golden.SweepCount -/
section PartSweepCount
noncomputable section
open scoped Classical
namespace Golden.Sweep
variable {P Q : Finset Pt} {e f : Edge} {s η : ℝ} {z : Pt}

def UniqueX (Q : Finset Pt) : Prop :=
  ∀ z ∈ Q, ∀ z' ∈ Q, z.1 = z'.1 → z = z'

theorem strip_unique (hP : Generic P) (η s : ℝ) : UniqueX (strip P η s) :=
  fun a ha b hb => hP.2.1 a (mem_strip.mp ha).1 b (mem_strip.mp hb).1

theorem adj_left (hQ : UniqueX Q) (he : Adj Q e) (hf : Adj Q f)
    (h : e.1 = f.1) : e = f := by
  have h₀ : e.1.1 = f.1.1 := congrArg Prod.fst h
  refine Prod.ext h (hQ _ he.2.1 _ hf.2.1 ?_)
  rcases lt_trichotomy e.2.1 f.2.1 with h' | h' | h'
  · exact (hf.2.2.2 _ he.2.1 ⟨h₀ ▸ he.2.2.1, h'⟩).elim
  · exact h'
  · exact (he.2.2.2 _ hf.2.1 ⟨h₀.symm ▸ hf.2.2.1, h'⟩).elim

theorem adj_right (hQ : UniqueX Q) (he : Adj Q e) (hf : Adj Q f)
    (h : e.2 = f.2) : e = f := by
  have h₀ : e.2.1 = f.2.1 := congrArg Prod.fst h
  refine Prod.ext (hQ _ he.1 _ hf.1 ?_) h
  rcases lt_trichotomy e.1.1 f.1.1 with h' | h' | h'
  · exact (he.2.2.2 _ hf.1 ⟨h', h₀.symm ▸ hf.2.2.1⟩).elim
  · exact h'
  · exact (hf.2.2.2 _ he.1 ⟨h', h₀ ▸ he.2.2.1⟩).elim

theorem adj_over (hQ : UniqueX Q) (he : Adj Q e) (hf : Adj Q f)
    (h₁ : between e z) (h₂ : between f z) : e = f := by
  apply adj_left hQ he hf
  apply hQ _ he.1 _ hf.1
  rcases lt_trichotomy e.1.1 f.1.1 with h | h | h
  · exact (he.2.2.2 _ hf.1 ⟨h,h₂.1.trans h₁.2⟩).elim
  · exact h
  · exact (hf.2.2.2 _ he.1 ⟨h,h₁.1.trans h₂.2⟩).elim

theorem card_gaps_le (hQ : UniqueX Q) : (gaps Q).card ≤ Q.card :=
  Finset.card_le_card_of_injOn Prod.fst
    (fun _ he => (mem_gaps.mp he).1)
    (fun _ he _ hf => adj_left hQ (mem_gaps.mp he) (mem_gaps.mp hf))

/-- Charge each active pair to one of two arrivals or a departure. -/
def charge (P : Finset Pt) (s : ℝ) (e : Edge) (i : ℕ × Pt) : Prop :=
  (i.1 = 0 ∧ Adj (strip P (i.2.2 - s) s) e ∧ e.1 = i.2) ∨
  (i.1 = 1 ∧ Adj (strip P (i.2.2 - s) s) e ∧ e.2 = i.2) ∨
  (i.1 = 2 ∧ Adj (strip P i.2.2 s) e ∧ between e i.2)

theorem charge_unique (hP : Generic P) {i : ℕ × Pt}
    (he : charge P s e i) (hf : charge P s f i) : e = f := by
  rcases he with ⟨hi,he,h⟩ | ⟨hi,he,h⟩ | ⟨hi,he,h⟩ <;>
    rcases hf with ⟨hi',hf,h'⟩ | ⟨hi',hf,h'⟩ | ⟨hi',hf,h'⟩
  all_goals first
    | exact adj_left (strip_unique hP _ _) he hf (h.trans h'.symm)
    | exact adj_right (strip_unique hP _ _) he hf (h.trans h'.symm)
    | exact adj_over (strip_unique hP _ _) he hf h h'
    | omega

theorem charge_exists (hP : Generic P) (he : e ∈ active P s) :
    ∃ i ∈ (Finset.range 3) ×ˢ P, charge P s e i := by
  obtain ⟨he,hv,hh⟩ := Finset.mem_filter.mp he
  obtain ⟨ha,hb,hx,hy⟩ := mem_edges.mp he
  unfold H at hh
  unfold v at hv
  by_cases h : ∃ z ∈ P, between e z ∧ hi e - s < z.2 ∧ z.2 < lo e
  · obtain ⟨z,hz,hx',hz₁,hz₂⟩ := h
    have hbz := below_le_bot hz hx' hz₂
    have hpos := (hP.1 z hz).2.2.1
    rcases bot_spec P e with h | ⟨u,hu,hux,huy,h⟩
    · linarith
    refine ⟨(2,u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simp),hu⟩,
      Or.inr (Or.inr ⟨rfl, ?_, hux⟩)⟩
    exact adj_of_interval he (max_le h.ge (by linarith)) (lt_min huy (by linarith))
  · have h₁ : hi e - s < lo e := by linarith
    have hstrip : Adj (strip P (hi e - s) s) e := by
      refine ⟨mem_strip.mpr ⟨ha,h₁.trans_le (min_le_left _ _),?_⟩,
        mem_strip.mpr ⟨hb,h₁.trans_le (min_le_right _ _),?_⟩,hx,?_⟩
      · rw [sub_add_cancel]; exact le_max_left _ _
      · rw [sub_add_cancel]; exact le_max_right _ _
      · intro z hz hzx
        obtain ⟨hz,hz₁,hz₂⟩ := mem_strip.mp hz
        rw [sub_add_cancel] at hz₂
        exact h ⟨z,hz,hzx,hz₁,(hy z hz hzx).resolve_right (not_lt.mpr hz₂)⟩
    rcases le_total e.2.2 e.1.2 with h₀ | h₀
    · rw [hi,max_eq_left h₀] at hstrip
      exact ⟨(0,e.1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simp),ha⟩,
        Or.inl ⟨rfl,hstrip,rfl⟩⟩
    · rw [hi,max_eq_right h₀] at hstrip
      exact ⟨(1,e.2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simp),hb⟩,
        Or.inr (Or.inl ⟨rfl,hstrip,rfl⟩)⟩

theorem card_active_le (hP : Generic P) (_hs : 0 < s) :
    (active P s).card ≤ 3 * P.card := by
  let i : Edge → ℕ × Pt := fun e =>
    if he : e ∈ active P s then (charge_exists hP he).choose else (0,(0,0))
  have hi : ∀ e ∈ active P s, i e ∈ Finset.range 3 ×ˢ P ∧ charge P s e (i e) := by
    intro e he
    simp only [i, dif_pos he]
    exact (charge_exists hP he).choose_spec
  calc
    _ ≤ (Finset.range 3 ×ˢ P).card := Finset.card_le_card_of_injOn i
      (fun _ he => (hi _ he).1) (by
        intro e he f hf h
        exact charge_unique hP (hi _ he).2 (h.symm ▸ (hi _ hf).2))
    _ = _ := by rw [Finset.card_product, Finset.card_range]

end Golden.Sweep
end

noncomputable section
open scoped Classical
namespace Golden.Sweep
variable {P Q : Finset Pt} {e f : Edge} {s η : ℝ} {z : Pt}

theorem fst_image (hQ : UniqueX Q) {b : Pt} (hb : b ∈ Q)
    (hmax : ∀ p ∈ Q, p.1 ≤ b.1) :
    (gaps Q).image Prod.fst = Q.erase b := by
  ext p
  rw [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨ha,hb',hx,_⟩ := mem_gaps.mp he
    exact ⟨fun h => (hx.trans_le (hmax _ hb')).ne (congrArg Prod.fst h), ha⟩
  · rintro ⟨hp',hp⟩
    have hpb := lt_of_le_of_ne (hmax p hp) (fun h => hp' (hQ _ hp _ hb h))
    let S := Q.filter fun z => p.1 < z.1
    obtain ⟨q,hq,hqmin⟩ := Finset.exists_min_image S Prod.fst
      ⟨b,Finset.mem_filter.mpr ⟨hb,hpb⟩⟩
    obtain ⟨hq,hpq⟩ := Finset.mem_filter.mp hq
    refine ⟨(p,q),mem_gaps.mpr ⟨hp,hq,hpq,?_⟩,rfl⟩
    intro z hz h
    exact h.2.not_ge (hqmin z (Finset.mem_filter.mpr ⟨hz,h.1⟩))

theorem snd_image (hQ : UniqueX Q) {a : Pt} (ha : a ∈ Q)
    (hmin : ∀ p ∈ Q, a.1 ≤ p.1) :
    (gaps Q).image Prod.snd = Q.erase a := by
  ext q
  rw [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨ha',hb,hx,_⟩ := mem_gaps.mp he
    exact ⟨fun h => ((hmin _ ha').trans_lt hx).ne (congrArg Prod.fst h.symm), hb⟩
  · rintro ⟨hq',hq⟩
    have haq := lt_of_le_of_ne (hmin q hq) (fun h => hq' (hQ _ hq _ ha h.symm))
    let S := Q.filter fun z => z.1 < q.1
    obtain ⟨p,hp,hpmax⟩ := Finset.exists_max_image S Prod.fst
      ⟨a,Finset.mem_filter.mpr ⟨ha,haq⟩⟩
    obtain ⟨hp,hpq⟩ := Finset.mem_filter.mp hp
    refine ⟨(p,q),mem_gaps.mpr ⟨hp,hq,hpq,?_⟩,rfl⟩
    intro z hz h
    exact h.1.not_ge (hpmax z (Finset.mem_filter.mpr ⟨hz,h.2⟩))

theorem telescope (hQ : UniqueX Q) {a b : Pt} (ha : a ∈ Q) (hb : b ∈ Q)
    (hmin : ∀ p ∈ Q, a.1 ≤ p.1) (hmax : ∀ p ∈ Q, p.1 ≤ b.1) :
    ∑ e ∈ gaps Q, w e = b.1 - a.1 := by
  have h₁ : Set.InjOn Prod.fst (↑(gaps Q) : Set Edge) :=
    fun _ he _ hf => adj_left hQ (mem_gaps.mp he) (mem_gaps.mp hf)
  have h₂ : Set.InjOn Prod.snd (↑(gaps Q) : Set Edge) :=
    fun _ he _ hf => adj_right hQ (mem_gaps.mp he) (mem_gaps.mp hf)
  unfold w
  rw [Finset.sum_sub_distrib, ← Finset.sum_image (f := Prod.fst) h₂,
      ← Finset.sum_image (f := Prod.fst) h₁, fst_image hQ hb hmax, snd_image hQ ha hmin]
  linarith [Q.sum_erase_add Prod.fst ha, Q.sum_erase_add Prod.fst hb]

theorem width_at_strip (hP : Generic P) (hs : 0 < s) (ha : 2 * disp P ≤ s)
    (hη : 0 ≤ η) (hη' : η < 1 - s) :
    1 - 2 * disp P / s ≤ ∑ e ∈ gaps (strip P η s), w e := by
  have hηb : η < η + s := by linarith
  have hηt : η + s ≤ 1 := by linarith
  have hne : (strip P η s).Nonempty := by
    by_contra h
    have h' : Vacant P 0 1 η (η + s) := by
      intro z hz _ _ hlo hhi
      exact h ⟨z,mem_strip.mpr ⟨hz,hlo,hhi.le⟩⟩
    linarith [area_le_disp (le_refl 0) zero_lt_one (le_refl 1) hη hηb hηt h']
  obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image (strip P η s) Prod.fst hne
  obtain ⟨b, hbS, hmax⟩ := Finset.exists_max_image (strip P η s) Prod.fst hne
  have xa := hP.1 a (mem_strip.mp haS).1
  have xb := hP.1 b (mem_strip.mp hbS).1
  have h₁ : Vacant P 0 a.1 η (η + s) := by
    intro z hz _ hx hlo hhi
    exact hx.not_ge (hmin z (mem_strip.mpr ⟨hz,hlo,hhi.le⟩))
  have h₂ : Vacant P b.1 1 η (η + s) := by
    intro z hz hx _ hlo hhi
    exact hx.not_ge (hmax z (mem_strip.mpr ⟨hz,hlo,hhi.le⟩))
  have hl := area_le_disp (le_refl 0) xa.1 xa.2.1.le hη hηb hηt h₁
  have hr := area_le_disp xb.1.le xb.2.1 (le_refl 1) hη hηb hηt h₂
  rw [telescope (strip_unique hP η s) haS hbS hmin hmax, sub_le_comm]
  apply (le_div_iff₀ hs).mpr
  linarith

end Golden.Sweep
end

noncomputable section
open scoped Classical
namespace Golden.Sweep
variable {P Q : Finset Pt} {e f : Edge} {s η : ℝ} {z : Pt}

/-! A finite quadrature rule for any prescribed finite set of endpoints.
This avoids a limiting argument in both sweep inequalities. -/

def pulse (l r x : ℝ) : ℝ := if l ≤ x ∧ x < r then 1 else 0

structure Rule (E : Finset ℝ) (u : ℝ) where
  eval : (ℝ → ℝ) → ℝ
  zero : eval (fun _ => 0) = 0
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  scale : ∀ (a : ℝ) f, eval (fun x => a * f x) = a * eval f
  mono : ∀ f g, (∀ x < u, f x ≤ g x) → eval f ≤ eval g
  len : ∀ l ∈ insert u E, ∀ r ∈ insert u E, eval (pulse l r) = max 0 (r - l)

theorem Rule.congr {E : Finset ℝ} {u : ℝ} (R : Rule E u) (f g : ℝ → ℝ)
    (h : ∀ x < u, f x = g x) : R.eval f = R.eval g :=
  le_antisymm (R.mono f g fun x hx => (h x hx).le) (R.mono g f fun x hx => (h x hx).ge)

theorem rule_exists (E : Finset ℝ) (u : ℝ) (hE : ∀ x ∈ E, x ≤ u) :
    Nonempty (Rule E u) := by
  induction E using Finset.strongInductionOn generalizing u with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with h | h
    · subst E
      exact ⟨⟨fun _ => 0,rfl,by simp,by simp,by simp,by simp⟩⟩
    let m := E.max' h
    have hm : m ∈ E := E.max'_mem h
    have hmu := hE m hm
    have hmx : ∀ x ∈ E, x ≤ m := fun x hx => E.le_max' x hx
    obtain ⟨R⟩ := ih (E.erase m) (Finset.erase_ssubset hm) m
      (fun x hx => hmx x (Finset.mem_of_mem_erase hx))
    have hlen : ∀ l ∈ E, ∀ r ∈ E, R.eval (pulse l r) = max 0 (r - l) := by
      simpa only [Finset.insert_erase hm] using R.len
    refine ⟨⟨fun f => R.eval f + (u - m) * f m, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [R.zero]
    · intro f g
      rw [R.add]
      ring
    · intro a f
      rw [R.scale]
      ring
    · intro f g hfg
      apply add_le_add (R.mono _ _ fun x hx => hfg x (hx.trans_le hmu))
      rcases hmu.eq_or_lt with heq | hlt
      · simp [heq]
      · exact mul_le_mul_of_nonneg_left (hfg m hlt) (sub_nonneg.mpr hmu)
    · intro l hl r hr
      rcases Finset.mem_insert.mp hl with h | hl
      · subst l
        have hru : r ≤ u := (Finset.mem_insert.mp hr).elim (fun h => h.le) (hE r)
        have h0 : pulse u r = fun _ => 0 := by
          funext x
          exact if_neg (fun h => (h.1.trans_lt h.2).not_ge hru)
        rw [h0, R.zero, max_eq_left (sub_nonpos.mpr hru)]
        ring
      rcases Finset.mem_insert.mp hr with h | hr
      · subst r
        have heq : R.eval (pulse l u) = R.eval (pulse l m) := by
          apply R.congr
          intro x hx
          simp [pulse, hx, hx.trans_le hmu]
        rw [heq, hlen l hl m hm, max_eq_right (sub_nonneg.mpr (hmx l hl)),
            max_eq_right (sub_nonneg.mpr (hE l hl))]
        rcases hmu.eq_or_lt with h | h
        · rw [h]; ring
        · rw [show pulse l u m = 1 from if_pos ⟨hmx l hl,h⟩]; ring
      · rw [hlen l hl r hr, show pulse l r m = 0 from
          if_neg (fun h => h.2.not_ge (hmx r hr))]
        ring

theorem Rule.sum {E : Finset ℝ} {u : ℝ} (R : Rule E u)
    {α : Type} (A : Finset α) (f : α → ℝ → ℝ) :
    R.eval (fun x => ∑ a ∈ A, f a x) = ∑ a ∈ A, R.eval (f a) := by
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using R.zero
  | @insert a A ha ih =>
      simp only [Finset.sum_insert ha]
      exact (R.add _ _).trans (congrArg (fun t => R.eval (f a) + t) ih)

end Golden.Sweep
end

noncomputable section
open scoped Classical
namespace Golden.Sweep
variable {P Q : Finset Pt} {e f : Edge} {s η : ℝ} {z : Pt}

def hits (P : Finset Pt) (η s : ℝ) : Finset Edge :=
  (edges P).filter fun e => left P e s ≤ η ∧ η < right P e s

theorem hits_inside (hη : 0 ≤ η) (hη' : η < 1 - s) :
    hits P η s = gaps (strip P η s) := by
  ext e
  rw [hits,Finset.mem_filter,mem_gaps]
  exact ⟨fun ⟨he,hl,hr⟩ => adj_of_interval he hl hr,interval_of_adj hη hη'⟩

theorem hits_outside (hη : ¬ (0 ≤ η ∧ η < 1 - s)) : hits P η s = ∅ := by
  ext e
  simp only [hits, Finset.mem_filter, Finset.notMem_empty, iff_false]
  exact fun ⟨_,hl,hr⟩ => hη (interval_in_range hl hr)

theorem hits_le (hP : Generic P) (η s : ℝ) :
    (hits P η s).card ≤ (strip P η s).card := by
  by_cases h : 0 ≤ η ∧ η < 1 - s
  · rw [hits_inside h.1 h.2]
    exact card_gaps_le (strip_unique hP η s)
  rw [hits_outside h, Finset.card_empty]
  exact Nat.zero_le _

theorem sum_pulses (P : Finset Pt) (s η : ℝ) :
    ∑ z ∈ P, pulse (z.2 - s) z.2 η = ((strip P η s).card : ℝ) := by
  unfold pulse strip
  rw [Finset.sum_boole]
  congr 2
  exact Finset.filter_congr fun z _ => by
    rw [sub_le_iff_le_add, and_comm]

def ends (P : Finset Pt) (s : ℝ) : Finset ℝ :=
  insert 0 (insert (1 - s)
    (((edges P).image (fun e => left P e s) ∪
      (edges P).image (fun e => right P e s)) ∪
     (P.image (fun z => z.2 - s) ∪ P.image Prod.snd)))

theorem sweep_rule (P : Finset Pt) (s : ℝ) : ∃ u, Nonempty (Rule (ends P s) u) := by
  have h : (ends P s).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  exact ⟨_,rule_exists _ ((ends P s).max' h) fun x hx => Finset.le_max' _ x hx⟩

theorem pulse_T {u : ℝ} (R : Rule (ends P s) u) (he : e ∈ edges P) :
    R.eval (pulse (left P e s) (right P e s)) = T P e s := by
  rw [T_eq]
  apply R.len
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun f => left P f s) he)))))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun f => right P f s) he)))))

theorem pulse_point {u : ℝ} (R : Rule (ends P s) u) (hz : z ∈ P) (hs : 0 < s) :
    R.eval (pulse (z.2 - s) z.2) = s := by
  rw [R.len, sub_sub_cancel, max_eq_right hs.le]
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun q => q.2 - s) hz)))))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem Prod.snd hz)))))

theorem sum_T_le (hP : Generic P) (hs : 0 < s) :
    ∑ e ∈ edges P, T P e s ≤ (P.card : ℝ) * s := by
  obtain ⟨u, ⟨R⟩⟩ := sweep_rule P s
  let f := fun e => pulse (left P e s) (right P e s)
  let g := fun z : Pt => pulse (z.2 - s) z.2
  calc
    _ = ∑ e ∈ edges P, R.eval (f e) :=
      Finset.sum_congr rfl fun _ he => (pulse_T R he).symm
    _ = R.eval (fun x => ∑ e ∈ edges P, f e x) := (R.sum _ f).symm
    _ ≤ R.eval (fun x => ∑ z ∈ P, g z x) := by
      apply R.mono
      intro x _
      dsimp only [f,g]
      rw [sum_pulses]
      unfold pulse
      rw [Finset.sum_boole]
      exact Nat.cast_le.mpr (hits_le hP x s)
    _ = ∑ _z ∈ P, s := (R.sum _ g).trans
      (Finset.sum_congr rfl fun _ hz => pulse_point R hz hs)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem sum_wT_ge (hP : Generic P) (hs : 0 < s) (ha : 2 * disp P ≤ s) (h₁ : s ≤ 1) :
    (1 - s) * (1 - 2 * disp P / s) ≤ ∑ e ∈ edges P, w e * T P e s := by
  obtain ⟨u, ⟨R⟩⟩ := sweep_rule P s
  let A := 1 - 2 * disp P / s
  let f := fun e x => w e * pulse (left P e s) (right P e s) x
  have hlen : R.eval (pulse 0 (1 - s)) = 1 - s := by
    rw [R.len, sub_zero, max_eq_right (sub_nonneg.mpr h₁)]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  calc
    _ = R.eval (fun x => A * pulse 0 (1 - s) x) := by
      rw [R.scale, hlen, mul_comm]
    _ ≤ R.eval (fun x => ∑ e ∈ edges P, f e x) := by
      apply R.mono
      intro x _
      have hw : (∑ e ∈ edges P, f e x) = ∑ e ∈ hits P x s, w e := by
        rw [hits,Finset.sum_filter]
        exact Finset.sum_congr rfl fun e _ => by
          simp [f,pulse,mul_ite]
      rw [hw]
      by_cases hx : 0 ≤ x ∧ x < 1 - s
      · rw [hits_inside hx.1 hx.2, pulse, if_pos hx, mul_one]
        exact width_at_strip hP hs ha hx.1 hx.2
      · rw [hits_outside hx, pulse, if_neg hx, mul_zero, Finset.sum_empty]
    _ = ∑ e ∈ edges P, R.eval (f e) := R.sum _ f
    _ = _ := Finset.sum_congr rfl fun e he => by
      dsimp only [f]
      rw [R.scale, pulse_T R he]

end Golden.Sweep
end
end PartSweepCount

/- Golden.SweepPerturb -/
section PartSweepPerturb
noncomputable section
open scoped Classical
namespace Golden

variable {P Q : Finset Pt} {ε : ℝ}

theorem Generic.inSquare (hP : Generic P) : InSquare P := by
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hP.1 p hp
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

theorem positive_area (P : Finset Pt) : ∃ a ∈ areas P, 0 < a := by
  let S := insert (1 : ℝ) ((P.filter fun p => 0 < p.1).image Prod.fst)
  have h : S.Nonempty := Finset.insert_nonempty _ _
  let x := S.min' h
  have hx : 0 < x := by
    have hh : x ∈ S := S.min'_mem h
    rcases Finset.mem_insert.mp hh with hh | hh
    · rw [hh]; exact zero_lt_one
    · obtain ⟨q,hq,hq'⟩ := Finset.mem_image.mp hh
      exact hq' ▸ (Finset.mem_filter.mp hq).2
  have hx1 : x ≤ 1 := S.min'_le _ (Finset.mem_insert_self _ _)
  refine ⟨x, ⟨0,x,0,1,le_refl _,hx,hx1,le_refl _,zero_lt_one,le_refl _,?_,by ring⟩, hx⟩
  intro p hp hp₀ hp₁ _ _
  exact hp₁.not_ge (S.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem Prod.fst (Finset.mem_filter.mpr ⟨hp,hp₀⟩))))

theorem disp_pos (P : Finset Pt) : 0 < disp P := by
  obtain ⟨a,⟨l,r,b,t,hl,hlr,hr,hb,hbt,ht,h,rfl⟩,ha⟩ := positive_area P
  exact ha.trans_le (area_le_disp hl hlr hr hb hbt ht h)

theorem disp_le_one (P : Finset Pt) : disp P ≤ 1 := by
  obtain ⟨a,ha,_⟩ := positive_area P
  apply csSup_le ⟨a,ha⟩
  rintro x ⟨l,r,b,t,hl,hrl,hr,hb,htb,ht,_,rfl⟩
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hrl.le)
    (show t - b ≤ 1 by linarith)).trans (by linarith)

/-- Shrink an empty rectangle by the displacement on all four sides. -/
theorem disp_transfer (hε : 0 < ε) (h : ∀ p ∈ P, ∃ q ∈ Q, distMax p q < ε) :
    disp Q ≤ disp P + 4 * ε := by
  obtain ⟨a,ha,_⟩ := positive_area Q
  apply csSup_le ⟨a,ha⟩
  rintro x ⟨l,r,b,t,hl,hlr,hr,hb,hbt,ht,hv,rfl⟩
  have hw : r - l ≤ 1 := by linarith
  have hh : t - b ≤ 1 := by linarith
  rcases le_or_gt (r - l) (2 * ε) with h₁ | h₁
  · exact (mul_le_of_le_one_right (sub_nonneg.mpr hlr.le) hh).trans
      (by linarith [disp_pos P])
  rcases le_or_gt (t - b) (2 * ε) with h₂ | h₂
  · exact (mul_le_of_le_one_left (sub_nonneg.mpr hbt.le) hw).trans
      (by linarith [disp_pos P])
  have hshrink : Vacant P (l + ε) (r - ε) (b + ε) (t - ε) := by
    intro p hp hp₁ hp₂ hp₃ hp₄
    obtain ⟨q,hq,hd⟩ := h p hp
    obtain ⟨h₃,h₄⟩ := max_lt_iff.mp hd
    obtain ⟨h₃,h₃'⟩ := abs_lt.mp h₃
    obtain ⟨h₄,h₄'⟩ := abs_lt.mp h₄
    apply hv q hq <;> linarith
  have harea := area_le_disp (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hshrink
  nlinarith [mul_le_mul_of_nonneg_left hw hε.le, mul_le_mul_of_nonneg_left hh hε.le]

private theorem avoid (S : Finset ℝ) {a b : ℝ} (h : a < b) :
    ∃ c, a < c ∧ c < b ∧ c ∉ S := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨c,hc,hc'⟩ := exists_between h
    exact ⟨c,hc,hc',Finset.notMem_empty _⟩
  | @insert x S _ ih =>
    rcases lt_or_ge a x with hx | hx
    · obtain ⟨c,hc,hc',hcS⟩ := ih (lt_min h hx)
      obtain ⟨hb,hx'⟩ := lt_min_iff.mp hc'
      exact ⟨c,hc,hb,fun h => (Finset.mem_insert.mp h).elim hx'.ne hcS⟩
    · obtain ⟨c,hc,hc',hcS⟩ := ih h
      exact ⟨c,hc,hc',fun h => (Finset.mem_insert.mp h).elim (hx.trans_lt hc).ne' hcS⟩

private theorem fresh_coord (S : Finset ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hε : 0 < ε) : ∃ y, 0 < y ∧ y < 1 ∧ |x - y| < ε ∧ y ∉ S := by
  have h : max 0 (x - ε) < min 1 (x + ε) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one,by linarith⟩, ⟨by linarith,by linarith⟩⟩
  obtain ⟨y,hy,hy',hyS⟩ := avoid S h
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hy
  obtain ⟨hc,hd⟩ := lt_min_iff.mp hy'
  exact ⟨y,ha,hc,abs_lt.mpr ⟨by linarith,by linarith⟩,hyS⟩

private theorem Generic.extend (hQ : Generic Q) (p : Pt)
    (hp : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) (hε : 0 < ε) :
    ∃ q, q ∉ Q ∧ distMax p q < ε ∧ Generic (insert q Q) := by
  obtain ⟨x,hx,hx',hpx,hxQ⟩ := fresh_coord (Q.image Prod.fst) hp.1 hp.2.1 hε
  obtain ⟨y,hy,hy',hpy,hyQ⟩ := fresh_coord (Q.image Prod.snd) hp.2.2.1 hp.2.2.2 hε
  let z : Pt := (x,y)
  have h₁ : ∀ w ∈ Q, z.1 ≠ w.1 :=
    fun w hw he => hxQ (Finset.mem_image.mpr ⟨w,hw,he.symm⟩)
  have h₂ : ∀ w ∈ Q, z.2 ≠ w.2 :=
    fun w hw he => hyQ (Finset.mem_image.mpr ⟨w,hw,he.symm⟩)
  refine ⟨z,fun hz => h₁ z hz rfl,max_lt hpx hpy,?_,?_,?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨hx,hx',hy,hy'⟩
    exact hQ.1 a ha
  · intro a ha b hb he
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · rfl
    · exact (h₁ _ hb he).elim
    · exact (h₁ _ ha he.symm).elim
    · exact hQ.2.1 _ ha _ hb he
  · intro a ha b hb he
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · rfl
    · exact (h₂ _ hb he).elim
    · exact (h₂ _ ha he.symm).elim
    · exact hQ.2.2 _ ha _ hb he

/-- Any configuration can be moved into generic position by a
cardinality-preserving map, with a pointwise displacement guarantee. -/
theorem generic_map (hP : InSquare P) (hε : 0 < ε) :
    ∃ f : Pt → Pt, Generic (P.image f) ∧ Set.InjOn f ↑P ∧
      ∀ p ∈ P, distMax p (f p) < ε := by
  induction P using Finset.induction_on with
  | empty => exact ⟨id,by simp [Generic],by simp,by simp⟩
  | @insert p P hp ih =>
    have hP' : InSquare P := fun a ha => hP a (Finset.mem_insert_of_mem ha)
    obtain ⟨f,hf,hfinj,hnear⟩ := ih hP'
    obtain ⟨q,hq,hpq,hQ⟩ := Generic.extend hf p (hP _ (Finset.mem_insert_self _ _)) hε
    let g := fun a : Pt => if a = p then q else f a
    have hgp : g p = q := if_pos rfl
    have hg : ∀ z ∈ P, g z = f z := by
      intro z hz
      exact if_neg (show z ≠ p from fun h => hp (h ▸ hz))
    have hgq : ∀ z ∈ P, g z ≠ g p :=
      fun z hz h => hq (Finset.mem_image.mpr ⟨z,hz, (hg z hz).symm.trans (h.trans hgp)⟩)
    refine ⟨g, ?_, ?_, ?_⟩
    · have hfg : P.image g = P.image f := Finset.image_congr (fun z hz => hg z hz)
      rwa [Finset.image_insert, hfg, hgp]
    · intro a ha b hb he
      rcases Finset.mem_insert.mp ha with h | ha
      · subst a
        rcases Finset.mem_insert.mp hb with h | hb
        · exact h.symm
        · exact (hgq _ hb he.symm).elim
      · rcases Finset.mem_insert.mp hb with h | hb
        · subst b; exact (hgq _ ha he).elim
        · rw [hg a ha,hg b hb] at he
          exact hfinj ha hb he
    · intro a ha
      rcases Finset.mem_insert.mp ha with h | ha
      · rw [h,hgp]; exact hpq
      · rw [hg a ha]; exact hnear a ha

theorem generic_image (hP : InSquare P) (hε : 0 < ε) :
    ∃ f : Pt → Pt, Generic (P.image f) ∧ Set.InjOn f ↑P ∧
      (∀ p ∈ P, distMax p (f p) < ε / 4) ∧ disp (P.image f) ≤ disp P + ε := by
  have h₄ : 0 < ε / 4 := by linarith
  obtain ⟨f,hf,hi,hd⟩ := generic_map hP h₄
  have h : disp (P.image f) ≤ disp P + 4 * (ε / 4) :=
    disp_transfer h₄ fun p hp => ⟨f p,Finset.mem_image_of_mem _ hp,hd p hp⟩
  exact ⟨f,hf,hi,hd,by linarith⟩

theorem generic_approx (hP : InSquare P) (hε : 0 < ε) :
    ∃ Q : Finset Pt, Generic Q ∧ Q.card = P.card ∧ disp Q ≤ disp P + ε := by
  obtain ⟨f,hf,hi,_,h⟩ := generic_image hP hε
  exact ⟨P.image f,hf,Finset.card_image_of_injOn hi,h⟩

theorem generic_card (N : ℕ) : ∃ P : Finset Pt, Generic P ∧ P.card = N := by
  induction N with
  | zero => exact ⟨∅,by simp [Generic],rfl⟩
  | succ N ih =>
    obtain ⟨P,hP,hc⟩ := ih
    obtain ⟨q,hq,_,hQ⟩ := Generic.extend hP (0,0) (by simp) zero_lt_one
    exact ⟨insert q P,hQ,by rw [Finset.card_insert_of_notMem hq, hc]⟩

theorem d_le_disp (hP : InSquare P) : d P.card ≤ disp P := by
  apply csInf_le _ (show disp P ∈ {a | ∃ Q : Finset Pt, InSquare Q ∧ Q.card = P.card ∧
    a = disp Q} from ⟨P,hP,rfl,rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨Q,_,_,rfl⟩
  exact (disp_pos _).le

theorem le_d_iff {N : ℕ} {r : ℝ} :
    r ≤ d N ↔ ∀ P : Finset Pt, Generic P → P.card = N → r ≤ disp P := by
  constructor
  · intro hr P hP hc
    subst N
    exact hr.trans (d_le_disp hP.inSquare)
  · intro hr
    obtain ⟨P,hP,hc⟩ := generic_card N
    unfold d
    refine le_csInf ⟨disp P,P,hP.inSquare,hc,rfl⟩ ?_
    rintro a ⟨Q,hQ,hc',rfl⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨S,hS,hcS,hdisp⟩ := generic_approx hQ hε
    exact (hr S hS (hcS.trans hc')).trans hdisp

theorem d_nonneg (N : ℕ) : 0 ≤ d N :=
  le_d_iff.mpr fun P _ _ => (disp_pos P).le

theorem le_mul_d_iff {N : ℕ} (hN : 0 < N) {r : ℝ} :
    r ≤ (N : ℝ) * d N ↔ ∀ P : Finset Pt, Generic P → P.card = N →
      r ≤ (N : ℝ) * disp P := by
  have h : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← div_le_iff₀' h, le_d_iff]
  constructor
  · intro hr P hP hc
    exact (div_le_iff₀' h).mp (hr P hP hc)
  · intro hr P hP hc
    exact (div_le_iff₀' h).mpr (hr P hP hc)

end Golden
end
end PartSweepPerturb

/- Golden.SweepBudget -/
section PartSweepBudget
noncomputable section
open MeasureTheory
namespace Golden.Sweep

/-- Signed contribution of a pair. The integration scale is s = τ exp(t). -/
def cost (P : Finset Pt) (a τ : ℝ) (f A B : ℝ → ℝ) (e : Edge) : ℝ :=
  ∫ t in Real.log (v e / τ)..Real.log (H P e / τ),
    (w e / a) * T P e (τ * Real.exp t) * f t -
      T P e (τ * Real.exp t) / (τ * Real.exp t) * A t - B t

variable {P : Finset Pt} {a τ s L : ℝ} {f A B : ℝ → ℝ} {e : Edge}

def window (P : Finset Pt) (τ : ℝ) (e : Edge) : Set ℝ :=
  Set.Ioo (Real.log (v e / τ)) (Real.log (H P e / τ))

def payoff (P : Finset Pt) (a τ : ℝ) (f A B : ℝ → ℝ) (e : Edge) : ℝ → ℝ :=
  (window P τ e).indicator (fun t =>
    (w e / a) * T P e (τ * Real.exp t) * f t -
      T P e (τ * Real.exp t) / (τ * Real.exp t) * A t - B t)

theorem T_zero {P : Finset Pt} {e : Edge} {s : ℝ}
    (h : ¬ (v e < s ∧ s < H P e)) : T P e s = 0 := by
  unfold T
  apply max_eq_left
  rcases le_or_gt s (v e) with hs | hs
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (sub_nonpos.mpr hs))
  · have h' : H P e ≤ s := le_of_not_gt (fun h' => h ⟨hs,h'⟩)
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (sub_nonpos.mpr h'))

theorem window_iff (hP : Generic P) (he : e ∈ edges P) (hτ : 0 < τ) (t : ℝ) :
    t ∈ window P τ e ↔ v e < τ * Real.exp t ∧ τ * Real.exp t < H P e := by
  obtain ⟨_,hv,hd,hu,hH,_,_⟩ := edge_bounds hP he
  have hp : 0 < H P e := by linarith
  rw [window, Set.mem_Ioo, Real.log_lt_iff_lt_exp (div_pos hv hτ),
      Real.lt_log_iff_exp_lt (div_pos hp hτ), div_lt_iff₀' hτ, lt_div_iff₀' hτ]

theorem payoff_eq (hP : Generic P) (he : e ∈ edges P) (hτ : 0 < τ) (t : ℝ) :
    payoff P a τ f A B e t =
      (w e / a) * T P e (τ * Real.exp t) * f t -
      T P e (τ * Real.exp t) / (τ * Real.exp t) * A t -
      if v e < τ * Real.exp t ∧ τ * Real.exp t < H P e then B t else 0 := by
  unfold payoff
  by_cases h : v e < τ * Real.exp t ∧ τ * Real.exp t < H P e
  · rw [Set.indicator_of_mem ((window_iff hP he hτ t).mpr h), if_pos h]
  · rw [Set.indicator_of_notMem (mt (window_iff hP he hτ t).mp h), if_neg h, T_zero h]
    ring

theorem payoff_integral (hP : Generic P) (he : e ∈ edges P) (hτ : 0 < τ) :
    (∫ t, payoff P a τ f A B e t) = cost P a τ f A B e := by
  obtain ⟨_,hv,hd,hu,hH,_,_⟩ := edge_bounds hP he
  have hle : v e / τ ≤ H P e / τ :=
    div_le_div_of_nonneg_right (by linarith) hτ.le
  unfold payoff window cost
  rw [integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le (Real.log_le_log (div_pos hv hτ) hle),
    integral_Ioc_eq_integral_Ioo]

theorem cont_T (P : Finset Pt) (e : Edge) (τ : ℝ) :
    Continuous (fun t : ℝ => T P e (τ * Real.exp t)) := by
  unfold T
  fun_prop

theorem payoff_integrable (hτ : 0 < τ) (hf : Integrable f) (hA : Integrable A)
    (hB : Integrable B) : Integrable (payoff P a τ f A B e) := by
  have hs : Continuous (fun t => τ * Real.exp t) := continuous_const.mul Real.continuous_exp
  have hn : ∀ t, τ * Real.exp t ≠ 0 := fun t => (mul_pos hτ (Real.exp_pos t)).ne'
  have h₁ : Continuous (fun t => w e / a * T P e (τ * Real.exp t)) :=
    continuous_const.mul (cont_T _ _ _)
  have h₂ : Continuous (fun t => T P e (τ * Real.exp t) / (τ * Real.exp t)) :=
    (cont_T _ _ _).div hs hn
  unfold payoff window
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  apply IntegrableOn.sub _ hB.integrableOn
  apply IntegrableOn.sub
  · exact IntegrableOn.continuousOn_mul_of_subset h₁.continuousOn hf.integrableOn
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self
  · exact IntegrableOn.continuousOn_mul_of_subset h₂.continuousOn hA.integrableOn
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self

def mainTerm (a τ L : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (Set.Icc (-L) L).indicator (fun t =>
    (1 - τ * Real.exp t) * (1 - 2 * a / (τ * Real.exp t)) * f t)

theorem mainTerm_integrable (hτ : 0 < τ) (hf : Integrable f) :
    Integrable (mainTerm a τ L f) := by
  have hs : Continuous (fun t => τ * Real.exp t) := continuous_const.mul Real.continuous_exp
  have hn : ∀ t, τ * Real.exp t ≠ 0 := fun t => (mul_pos hτ (Real.exp_pos t)).ne'
  have h₁ : Continuous (fun t => (1 - τ * Real.exp t) * (1 - 2 * a / (τ * Real.exp t))) :=
    (continuous_const.sub hs).mul (continuous_const.sub (continuous_const.div hs hn))
  unfold mainTerm
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (IntegrableOn.continuousOn_mul h₁.continuousOn hf.integrableOn isCompact_Icc)

theorem mainTerm_integral (hL : 0 < L) :
    (∫ t, mainTerm a τ L f t) =
      ∫ t in -L..L, (1 - τ * Real.exp t) * (1 - 2 * a / (τ * Real.exp t)) * f t := by
  unfold mainTerm
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (show -L ≤ L by linarith)]

theorem mainTerm_bound (hP : Generic P) (ha : disp P ≤ a) (hτ : 0 < τ)
    (hwin : ∀ t ∈ Set.Icc (-L) L, 2 * a ≤ τ * Real.exp t ∧ τ * Real.exp t ≤ 1)
    (hf₀ : ∀ t, 0 ≤ f t) (t : ℝ) :
    mainTerm a τ L f t ≤ (∑ e ∈ edges P, w e * T P e (τ * Real.exp t)) * f t := by
  have hs := mul_pos hτ (Real.exp_pos t)
  by_cases ht : t ∈ Set.Icc (-L) L
  · obtain ⟨h₁,h₂⟩ := hwin t ht
    rw [mainTerm,Set.indicator_of_mem ht]
    apply mul_le_mul_of_nonneg_right _ (hf₀ t)
    refine le_trans ?_ (sum_wT_ge hP hs (by linarith) h₂)
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h₂)
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by norm_num)) hs.le) _
  · rw [mainTerm,Set.indicator_of_notMem ht]
    exact mul_nonneg (Finset.sum_nonneg fun e he =>
      mul_nonneg (edge_bounds hP he).1.le (le_max_left _ _)) (hf₀ t)

theorem payoff_sum (hP : Generic P) (ha : 0 < a) (hτ : 0 < τ) (t : ℝ) :
    a * (∑ e ∈ edges P, payoff P a τ f A B e t) =
      (∑ e ∈ edges P, w e * T P e (τ * Real.exp t)) * f t -
      a * ((∑ e ∈ edges P, T P e (τ * Real.exp t)) / (τ * Real.exp t) * A t +
        ((active P (τ * Real.exp t)).card : ℝ) * B t) := by
  let s := τ * Real.exp t
  have hB : (∑ e ∈ edges P, if v e < s ∧ s < H P e then B t else 0) =
      ((active P s).card : ℝ) * B t := by
    unfold active
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have heq : (∑ e ∈ edges P, payoff P a τ f A B e t) =
      ∑ e ∈ edges P,
        (w e / a * T P e s * f t - T P e s / s * A t -
          if v e < s ∧ s < H P e then B t else 0) :=
    Finset.sum_congr rfl fun _ he => payoff_eq hP he hτ t
  have hw : a * (∑ e ∈ edges P, w e / a * T P e s * f t) =
      (∑ e ∈ edges P, w e * T P e s) * f t := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    field_simp
  have hA : (∑ e ∈ edges P, T P e s / s * A t) =
      (∑ e ∈ edges P, T P e s) / s * A t := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
  rw [heq,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hB,hA,mul_sub,mul_sub,hw]
  dsimp only [s]
  ring

theorem budget_pointwise (hP : Generic P) (ha : disp P ≤ a) (hτ : 0 < τ)
    (hwin : ∀ t ∈ Set.Icc (-L) L, 2 * a ≤ τ * Real.exp t ∧ τ * Real.exp t ≤ 1)
    (hf₀ : ∀ t, 0 ≤ f t) (hA₀ : ∀ t, 0 ≤ A t) (hB₀ : ∀ t, 0 ≤ B t) (t : ℝ) :
    mainTerm a τ L f t - a * P.card * (A t + 3 * B t) ≤
      a * ∑ e ∈ edges P, payoff P a τ f A B e t := by
  have hs := mul_pos hτ (Real.exp_pos t)
  have hap := (disp_pos P).trans_le ha
  have ha' := (div_le_iff₀ hs).mpr (sum_T_le hP hs)
  have hb' : ((active P (τ * Real.exp t)).card : ℝ) ≤ 3 * P.card := by
    exact_mod_cast card_active_le hP hs
  rw [payoff_sum hP hap hτ]
  apply sub_le_sub (mainTerm_bound hP ha hτ hwin hf₀ t)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right ha' (hA₀ t))
    (mul_le_mul_of_nonneg_right hb' (hB₀ t))) hap.le) ?_
  exact le_of_eq (by ring)

theorem budget (hP : Generic P) (ha : disp P ≤ a) (hτ : 0 < τ) (hL : 0 < L)
    (hwin : ∀ t ∈ Set.Icc (-L) L, 2 * a ≤ τ * Real.exp t ∧ τ * Real.exp t ≤ 1)
    (hf : Integrable f) (hA : Integrable A) (hB : Integrable B)
    (hf₀ : ∀ t, 0 ≤ f t) (hA₀ : ∀ t, 0 ≤ A t) (hB₀ : ∀ t, 0 ≤ B t) :
    (∫ t in -L..L, (1 - τ * Real.exp t) * (1 - 2 * a / (τ * Real.exp t)) * f t) -
      a * P.card * ((∫ t, A t) + 3 * (∫ t, B t)) ≤ a * ∑ e ∈ edges P, cost P a τ f A B e := by
  have hi : ∀ e ∈ edges P, Integrable (payoff P a τ f A B e) :=
    fun _ _ => payoff_integrable hτ hf hA hB
  have h₁ := (mainTerm_integrable (a := a) (L := L) hτ hf)
  have h₂ : Integrable (fun t => a * P.card * (A t + 3 * B t)) :=
    (hA.add (hB.const_mul 3)).const_mul (a * P.card)
  have h₃ := (integrable_finsetSum _ hi).const_mul a
  calc
    _ = ∫ t, mainTerm a τ L f t - a * P.card * (A t + 3 * B t) := by
      rw [integral_sub h₁ h₂, mainTerm_integral hL, integral_const_mul,
          integral_add hA (hB.const_mul 3), integral_const_mul]
    _ ≤ ∫ t, a * ∑ e ∈ edges P, payoff P a τ f A B e t :=
      integral_mono (h₁.sub h₂) h₃ (budget_pointwise hP ha hτ hwin hf₀ hA₀ hB₀)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ hi]
      exact congrArg (fun x => a * x) (Finset.sum_congr rfl fun _ he =>
        payoff_integral hP he hτ)

end Golden.Sweep
end
end PartSweepBudget

/- Golden.SweepCritical -/
section PartSweepCritical
noncomputable section
namespace Golden.Sweep

/-- At a counterexample of minimal cardinality the boundary population
controls the loss in the lower estimate for the sum of the tent heights. -/
def DeficitBound (P : Finset Pt) (a : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s →
    a * ((P.card:ℝ) - ∑ e ∈ edges P, T P e s / s) ≤ 2*gamma*s + a/s

/-- Analytic input for the square-root estimate. -/
def CriticalStep (C : ℝ) : Prop :=
  ∀ {P : Finset Pt} {a : ℝ}, Generic P → 0 < a → a ≤ 1/2 → disp P ≤ a →
    (P.card:ℝ)*a ≤ gamma → DeficitBound P a → gamma - C*Real.sqrt a ≤ (P.card:ℝ)*a

end Golden.Sweep
end
end PartSweepCritical

/- Golden.EnvelopeSigned -/
section PartEnvelopeSigned
noncomputable section
open MeasureTheory
namespace Golden.Sweep

variable {P : Finset Pt} {a s : ℝ} {f A B : ℝ → ℝ}

/-- Outside the useful band the linear lower bound is nonpositive. -/
theorem sum_wT_all (hP : Generic P) (ha : disp P ≤ a) (hs : 0 < s) :
    1 - s - 2*(a/s) ≤ ∑ e ∈ edges P, w e * T P e s := by
  rcases le_or_gt (1 - s - 2*(a/s)) 0 with h | h
  · exact h.trans (Finset.sum_nonneg fun e he =>
      mul_nonneg (edge_bounds hP he).1.le (le_max_left _ _))
  have ha' := (disp_pos P).trans_le ha
  have hu : s ≤ 1 := by linarith [div_pos ha' hs]
  have hl : 2 * disp P ≤ s := by
    have hm : 2*a/s ≤ 1 := by rw [mul_div_assoc]; linarith
    linarith [(div_le_iff₀ hs).mp hm]
  have hd : 2 * disp P / s ≤ 2 * (a/s) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha hs.le) (by norm_num)
  refine le_trans ?_ (sum_wT_ge hP hs hl hu)
  linarith [mul_pos hs (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) (disp_pos P)) hs)]

/-- Use the deficit for the signed term only. -/
private theorem signed_pair (hP : Generic P) (ha : 0 < a) (hs : 0 < s)
    (hD : DeficitBound P a) (x : ℝ) :
    a * ((∑ e ∈ edges P, T P e s) / s) * x ≤
      a * P.card * x + (2*gamma*s + a/s) * |x| := by
  have hd := hD s hs
  rw [← Finset.sum_div] at hd
  have ht := (div_le_iff₀ hs).mpr (sum_T_le hP hs)
  have hp := mul_nonneg ha.le (sub_nonneg.mpr ht)
  have h := (mul_le_mul_of_nonneg_left (neg_le_abs x) hp).trans
    (mul_le_mul_of_nonneg_right hd (abs_nonneg x))
  linarith only [h]

/-- The factor multiplying the square root of the empty-area bound. -/
def signedLoss (f A : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp t * f t + 2 * (Real.exp (-t) * f t) +
    2*gamma * (Real.exp t * |A t|) + Real.exp (-t) * |A t|

private theorem scaled_loss (ha : 0 < a) (t : ℝ) :
    Real.sqrt a * signedLoss f A t =
      (Real.sqrt a * Real.exp t + 2 * (a / (Real.sqrt a * Real.exp t))) * f t +
      (2*gamma * (Real.sqrt a * Real.exp t) + a / (Real.sqrt a * Real.exp t)) * |A t| := by
  have he : a / (Real.sqrt a * Real.exp t) = Real.sqrt a * Real.exp (-t) := by
    rw [Real.exp_neg]
    field_simp
    exact (Real.sq_sqrt ha.le).symm
  rw [he, signedLoss]
  ring

private theorem signed_point (hP : Generic P) (ha : disp P ≤ a) (hD : DeficitBound P a)
    (hf₀ : ∀ t, 0 ≤ f t) (hB₀ : ∀ t, 0 ≤ B t) (t : ℝ) :
    f t - Real.sqrt a * signedLoss f A t - a * P.card * (A t + 3 * B t) ≤
      a * ∑ e ∈ edges P, payoff P a (Real.sqrt a) f A B e t := by
  have hap := (disp_pos P).trans_le ha
  have hτ := Real.sqrt_pos.mpr hap
  have hs := mul_pos hτ (Real.exp_pos t)
  have hmain := mul_le_mul_of_nonneg_right (sum_wT_all hP ha hs) (hf₀ t)
  have hA := signed_pair hP hap hs hD (A t)
  have hb' : ((active P (Real.sqrt a * Real.exp t)).card : ℝ) ≤ 3 * P.card := by
    exact_mod_cast card_active_le hP hs
  have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (hB₀ t)) hap.le
  rw [payoff_sum hP hap hτ, scaled_loss hap]
  linarith only [hmain,hA,hB]


/-- Integrate over the full logarithmic height axis. The penalty uses
absolute first exponential moments, so no truncation is needed. -/
theorem signed_budget (hP : Generic P) (ha : disp P ≤ a) (hD : DeficitBound P a)
    (hf : Integrable f) (hA : Integrable A) (hB : Integrable B)
    (hf₀ : ∀ t, 0 ≤ f t) (hB₀ : ∀ t, 0 ≤ B t)
    (hloss : Integrable (signedLoss f A)) :
    (∫ t, f t) - Real.sqrt a * (∫ t, signedLoss f A t) -
      a * P.card * ((∫ t, A t) + 3 * (∫ t, B t)) ≤
      a * ∑ e ∈ edges P, cost P a (Real.sqrt a) f A B e := by
  have hτ := Real.sqrt_pos.mpr ((disp_pos P).trans_le ha)
  have hi : ∀ e ∈ edges P, Integrable (payoff P a (Real.sqrt a) f A B e) :=
    fun _ _ => payoff_integrable hτ hf hA hB
  have h₁ : Integrable (fun t => f t - Real.sqrt a * signedLoss f A t) :=
    hf.sub (hloss.const_mul _)
  have h₂ : Integrable (fun t => a * P.card * (A t + 3 * B t)) :=
    (hA.add (hB.const_mul 3)).const_mul (a * P.card)
  have h₃ := (integrable_finsetSum _ hi).const_mul a
  calc
    _ = ∫ t, f t - Real.sqrt a * signedLoss f A t - a * P.card * (A t + 3 * B t) := by
      rw [integral_sub h₁ h₂, integral_sub hf (hloss.const_mul _), integral_const_mul,
        integral_const_mul, integral_add hA (hB.const_mul 3), integral_const_mul]
    _ ≤ ∫ t, a * ∑ e ∈ edges P, payoff P a (Real.sqrt a) f A B e t :=
      integral_mono (h₁.sub h₂) h₃ (signed_point hP ha hD hf₀ hB₀)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ hi]
      exact congrArg (fun x => a * x) (Finset.sum_congr rfl fun _ he =>
        payoff_integral hP he hτ)

/-- A single constant works for every generic configuration and area
bound, with no sign hypothesis on A. -/
theorem signed_step {I : ℝ} (hI : 0 < I)
    (hf : Integrable f) (hA : Integrable A) (hB : Integrable B)
    (hf₀ : ∀ t, 0 ≤ f t) (hB₀ : ∀ t, 0 ≤ B t)
    (hfm : (∫ t, f t) = I) (hAm : (∫ t, A t) = alpha*I) (hBm : (∫ t, B t) = beta*I)
    (hfp : Integrable (fun t => Real.exp t * f t))
    (hfn : Integrable (fun t => Real.exp (-t) * f t))
    (hAp : Integrable (fun t => Real.exp t * |A t|))
    (hAn : Integrable (fun t => Real.exp (-t) * |A t|))
    (hc : ∀ {P : Finset Pt} {a : ℝ}, Generic P → 0 < a → disp P ≤ a →
      ∀ e ∈ edges P, cost P a (Real.sqrt a) f A B e ≤ 0) :
    ∃ C : ℝ, 4 ≤ C ∧ CriticalStep C := by
  have hloss : Integrable (signedLoss f A) :=
    ((hfp.add (hfn.const_mul 2)).add (hAp.const_mul (2*gamma))).add hAn
  let M := ∫ t, signedLoss f A t
  let C := max 4 (gamma*M/I)
  have hC : gamma*M ≤ C*I := (div_le_iff₀ hI).mp (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro P a hP ha _ hδ _ hD
  have h := (signed_budget hP hδ hD hf hA hB hf₀ hB₀ hloss).trans
    (mul_nonpos_of_nonneg_of_nonpos ha.le (Finset.sum_nonpos (hc hP ha hδ)))
  rw [hfm,hAm,hBm] at h
  have hg := mul_nonpos_of_nonneg_of_nonpos gamma_pos.le h
  have hi : gamma * (alpha*I + 3*(beta*I)) = I := by
    linarith only [congrArg (fun x : ℝ => x * I) mass_eq]
  have hup := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg a)
  apply (mul_le_mul_iff_left₀ hI).mp
  unfold M at hup
  linarith only [hg,hup,congrArg (fun x : ℝ => x * a * P.card) hi]

end Golden.Sweep
end
end PartEnvelopeSigned

/- Golden.SweepCriticalCore -/
section PartSweepCriticalCore
noncomputable section
open scoped Classical
namespace Golden.Sweep

variable {P Q : Finset Pt} {s η a C : ℝ}

def middleRows (P : Finset Pt) (s : ℝ) : Finset Pt :=
  P.filter fun z => s < z.2 ∧ z.2 < 1 - s

theorem inner_subset (P : Finset Pt) (s : ℝ) : middleRows P s ⊆ P :=
  Finset.filter_subset _ _

theorem gaps_lower (hQ : UniqueX Q) : Q.card ≤ (gaps Q).card + 1 := by
  rcases Q.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image Q Prod.fst h
  have hle : (Q.erase b).card ≤ (gaps Q).card := by
    rw [← fst_image hQ hb hmax]
    exact Finset.card_image_le
  exact (Finset.card_erase_add_one hb).ge.trans (Nat.add_le_add_right hle 1)

theorem hits_lower (hP : Generic P) (s η : ℝ) :
    ((strip (middleRows P s) η s).card : ℝ) ≤ ((hits P η s).card:ℝ) + pulse 0 (1-s) η := by
  by_cases h : 0 ≤ η ∧ η < 1 - s
  · rw [hits_inside h.1 h.2, pulse, if_pos h]
    have hsub : strip (middleRows P s) η s ⊆ strip P η s := by
      intro z hz
      obtain ⟨hz,h₁,h₂⟩ := mem_strip.mp hz
      exact mem_strip.mpr ⟨inner_subset P s hz,h₁,h₂⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (gaps_lower (strip_unique hP η s))
  · have he : strip (middleRows P s) η s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hz,h₁,h₂⟩ := mem_strip.mp hz
      obtain ⟨_,h₃,h₄⟩ := Finset.mem_filter.mp hz
      exact h ⟨by linarith, h₁.trans h₄⟩
    simp [he, hits_outside h, pulse, h]

/-- Each retained point contributes the full length s. At a nonempty legal
placement one fewer gap than points must be counted. -/
theorem sum_T_lower (hP : Generic P) (hs : 0 < s) (hs' : s ≤ 1) :
    ((middleRows P s).card:ℝ) * s ≤ (∑ e ∈ edges P, T P e s) + (1-s) := by
  obtain ⟨u, ⟨R⟩⟩ := sweep_rule P s
  let f := fun e => pulse (left P e s) (right P e s)
  let g := fun z : Pt => pulse (z.2 - s) z.2
  have hlen : R.eval (pulse 0 (1 - s)) = 1 - s := by
    rw [R.len, sub_zero, max_eq_right (sub_nonneg.mpr hs')]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  calc
    _ = ∑ _z ∈ middleRows P s, s := by rw [Finset.sum_const,nsmul_eq_mul]
    _ = R.eval (fun x => ∑ z ∈ middleRows P s, g z x) := by
      rw [R.sum _ g]
      exact Finset.sum_congr rfl fun _ hz => (pulse_point R (inner_subset P s hz) hs).symm
    _ ≤ R.eval (fun x => (∑ e ∈ edges P, f e x) + pulse 0 (1-s) x) := by
      apply R.mono
      intro x _
      dsimp only [f,g]
      rw [sum_pulses]
      unfold pulse
      rw [Finset.sum_boole]
      exact hits_lower hP s x
    _ = _ := by
      rw [R.add, R.sum _ f, hlen]
      exact congrArg (· + (1-s)) (Finset.sum_congr rfl fun _ he => pulse_T R he)

def stretch (s : ℝ) (z : Pt) : Pt := (z.1,(z.2-s)/(1-2*s))

theorem stretch_generic (hP : Generic P) (hs : s < 1/2) :
    Generic ((middleRows P s).image (stretch s)) := by
  have hpos : 0 < 1-2*s := by linarith
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp,h₁,h₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hx',_⟩ := hP.1 p hp
    exact ⟨hx,hx',div_pos (sub_pos.mpr h₁) hpos,(div_lt_iff₀ hpos).mpr (by linarith)⟩
  · intro z hz w hw h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    rw [hP.2.1 _ (inner_subset P s hp) _ (inner_subset P s hq) h]
  · intro z hz w hw h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    change (p.2-s)/(1-2*s) = (q.2-s)/(1-2*s) at h
    have h' : p.2 = q.2 := by linarith [(div_left_inj' hpos.ne').mp h]
    rw [hP.2.2 _ (inner_subset P s hp) _ (inner_subset P s hq) h']

theorem stretch_bound (ha : disp P ≤ a) (hs : 0 < s) (hs' : s < 1/2) :
    disp ((middleRows P s).image (stretch s)) ≤ a / (1-2*s) := by
  have hpos : 0 < 1-2*s := by linarith
  obtain ⟨x,hx,_⟩ := positive_area ((middleRows P s).image (stretch s))
  refine csSup_le ⟨x,hx⟩ ?_
  rintro _ ⟨l,r,b,t,hl,hlr,hr,hb,hbt,ht,hv,rfl⟩
  have h₀ : s ≤ s+b*(1-2*s) := le_add_of_nonneg_right (mul_nonneg hb hpos.le)
  have h₁ : s+t*(1-2*s) ≤ 1-s := by linarith [mul_le_of_le_one_left hpos.le ht]
  have h₂ : s+b*(1-2*s) < s+t*(1-2*s) :=
    add_lt_add_right (mul_lt_mul_of_pos_right hbt hpos) s
  have hrect : Vacant P l r (s+b*(1-2*s)) (s+t*(1-2*s)) := by
    intro p hp hpl hpr hpb hpt
    have hm : p ∈ middleRows P s :=
      Finset.mem_filter.mpr ⟨hp,h₀.trans_lt hpb,hpt.trans_le h₁⟩
    exact hv _ (Finset.mem_image_of_mem (stretch s) hm) hpl hpr
      ((lt_div_iff₀ hpos).mpr (by linarith)) ((div_lt_iff₀ hpos).mpr (by linarith))
  have harea := area_le_disp hl hlr hr (hs.le.trans h₀) h₂ (by linarith) hrect
  apply (le_div_iff₀ hpos).mpr
  exact (by ring : (r-l)*(t-b)*(1-2*s) =
    (r-l)*(s+t*(1-2*s)-(s+b*(1-2*s)))).le.trans (harea.trans ha)

/-- Scaling the error back from the inner rectangle costs at most C√a. -/
theorem stretch_error (ha : 0 < a) (hs : 0 < s) (hs' : s < 1/2) :
    Real.sqrt (a / (1-2*s)) * (1-2*s) ≤ Real.sqrt a := by
  have ht : 0 < 1-2*s := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (div_pos ha ht).le, pow_two, ← mul_assoc,
    div_mul_cancel₀ _ ht.ne']
  exact mul_le_of_le_one_right ha.le (by linarith)

theorem middle_card (hP : Generic P) (ha : disp P ≤ a) (hC : 0 < C)
    (hbad : (P.card:ℝ)*a < gamma - C * Real.sqrt a)
    (ih : ∀ Q : Finset Pt, Q.card < P.card → Generic Q →
      ∀ b : ℝ, disp Q ≤ b → gamma - C*Real.sqrt b ≤ (Q.card:ℝ)*b)
    (hs : 0 < s) (hs' : s < 1/2) :
    a * ((P.card:ℝ) - ((middleRows P s).card:ℝ)) ≤ 2*gamma*s := by
  have ha' := (disp_pos P).trans_le ha
  rcases (Finset.card_le_card (inner_subset P s)).eq_or_lt with heq | hlt
  · rw [heq, sub_self, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) gamma_pos.le) hs.le
  have ht : 0 < 1-2*s := by linarith
  let Q := (middleRows P s).image (stretch s)
  have hle : Q.card ≤ (middleRows P s).card := Finset.card_image_le
  have h := ih Q (hle.trans_lt hlt) (stretch_generic hP hs') _ (stretch_bound ha hs hs')
  have hq : gamma * (1-2*s) - C*Real.sqrt a ≤ ((middleRows P s).card:ℝ)*a := by
    calc
      _ ≤ (gamma - C*Real.sqrt (a/(1-2*s))) * (1-2*s) := by
        rw [sub_mul, mul_assoc C]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (stretch_error ha' hs hs') hC.le) _
      _ ≤ (Q.card:ℝ)*(a/(1-2*s))*(1-2*s) := mul_le_mul_of_nonneg_right h ht.le
      _ ≤ _ := by
        rw [mul_assoc, div_mul_cancel₀ _ ht.ne']
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) ha'.le
  linarith only [hbad,hq]

/-- The minimal-counterexample hypothesis is used only for s below 1/2
and only when the middle rectangle has fewer points. -/
theorem deficit_of_smaller (hP : Generic P) (ha : disp P ≤ a) (hC : 0 < C)
    (hbad : (P.card:ℝ)*a < gamma - C * Real.sqrt a)
    (ih : ∀ Q : Finset Pt, Q.card < P.card → Generic Q →
      ∀ b : ℝ, disp Q ≤ b → gamma - C*Real.sqrt b ≤ (Q.card:ℝ)*b) :
    DeficitBound P a := by
  intro s hs
  have ha' := (disp_pos P).trans_le ha
  rcases lt_or_ge s (1/2) with hs' | hs'
  · have hmid := middle_card hP ha hC hbad ih hs hs'
    have ht := sum_T_lower hP hs (by linarith)
    have hgap : ((middleRows P s).card:ℝ) - (∑ e ∈ edges P, T P e s / s) ≤ 1 / s := by
      rw [← Finset.sum_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hs]
      linarith only [ht,hs]
    have hmul := mul_le_mul_of_nonneg_left hgap ha'.le
    rw [← mul_div_assoc, mul_one] at hmul
    linarith only [hmid,hmul]
  · have hsum : 0 ≤ ∑ e ∈ edges P, T P e s / s := by
      exact Finset.sum_nonneg fun _ _ => div_nonneg (le_max_left _ _) hs.le
    have hNa : (P.card:ℝ)*a ≤ gamma :=
      hbad.le.trans (sub_le_self _ (mul_nonneg hC.le (Real.sqrt_nonneg _)))
    linarith only [hNa, mul_nonneg ha'.le hsum, div_pos ha' hs,
      mul_le_mul_of_nonneg_left hs' gamma_pos.le]

end Golden.Sweep
end
end PartSweepCriticalCore

/- Golden.CoerciveUpperBox -/
section PartCoerciveUpperBox
/-!
The golden lattice covering argument of Huang, arXiv:2612.48008v1,
Lemma 4.2. The first construction has width one. The shortage argument
also uses the covering lemma for widths up to phi.
-/

noncomputable section
namespace Golden.Upper

theorem sqrt_eq : Real.sqrt 5 = 2*phi - 1 := by unfold phi; ring

theorem phi_cubed : phi^3 = phi + phi^2 := by
  rw [pow_succ, phi_sq]
  nlinarith only [phi_sq]

theorem volume : phi^3 = gamma * Real.sqrt 5 := by
  have hp := root5_pos
  rw [phi_cubed, phi_sq]
  unfold gamma phi
  field_simp
  ring

def X (m k : ℤ) : ℝ := (m : ℝ) - k*phi
def Y (m k : ℤ) : ℝ := (m : ℝ) - k*(1-phi)

theorem Y_eq (m k : ℤ) : Y m k = X m k + k*Real.sqrt 5 := by
  unfold X Y
  rw [sqrt_eq]
  ring

def Hits (l r b t : ℝ) : Prop :=
  ∃ m k : ℤ, l < X m k ∧ X m k < r ∧ b < Y m k ∧ Y m k < t

theorem integer_between {l r : ℝ} (h : l + 1 < r) :
    ∃ k : ℤ, l < (k : ℝ) ∧ (k : ℝ) < r := by
  refine ⟨⌊l⌋ + 1, ?_⟩
  push_cast
  exact ⟨Int.lt_floor_add_one l, (add_le_add_left (Int.floor_le l) 1).trans_lt h⟩

theorem hit_wide {l r b t : ℝ} (hx : 1 < r-l) (hy : 1 < t-b)
    (hs : 2 + Real.sqrt 5 < (r-l)+(t-b)) : Hits l r b t := by
  have hp := root5_pos
  have hgap : (b-r+1)/Real.sqrt 5 + 1 < (t-l-1)/Real.sqrt 5 := by
    rw [lt_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  obtain ⟨k, hk, hk'⟩ := integer_between hgap
  rw [div_lt_iff₀ hp, sqrt_eq] at hk
  rw [lt_div_iff₀ hp, sqrt_eq] at hk'
  let low := max (l+k*phi) (b+k*(1-phi))
  let high := min (r+k*phi) (t+k*(1-phi))
  have hlow : low + 1 < high := by
    unfold low high
    rw [← lt_sub_iff_add_lt, max_lt_iff, lt_sub_iff_add_lt, lt_sub_iff_add_lt,
        lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith
  obtain ⟨m, hm, hm'⟩ := integer_between hlow
  obtain ⟨hl, hb⟩ := max_lt_iff.mp hm
  obtain ⟨hr, ht⟩ := lt_min_iff.mp hm'
  refine ⟨m, k, ?_⟩
  unfold X Y
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem hit_normal {l r b t : ℝ} (hx : 1 < r-l) (hx' : r-l ≤ phi)
    (_hy : b < t) (ha : phi^3 < (r-l)*(t-b)) : Hits l r b t := by
  have hpos : 0 < r-l := by linarith
  have he : 2 + Real.sqrt 5 = phi + phi^2 := by rw [sqrt_eq, phi_sq]; ring
  have hh : 1 < t-b := by
    by_contra! hsmall
    have hle := mul_le_mul_of_nonneg_left hsmall hpos.le
    linarith [phi_cubed, phi_sq, phi_pos]
  apply hit_wide hx hh
  rw [he]
  by_contra! hsum
  have hle := mul_le_mul_of_nonneg_left hsum hpos.le
  have haux := mul_nonneg (sub_nonneg.mpr hx')
    (show 0 ≤ phi^2 - (r-l) by linarith [phi_sq])
  nlinarith only [ha, hle, haux]

theorem unscale {l r b t : ℝ} (h : Hits (phi*l) (phi*r) (-mid*t) (-mid*b)) :
    Hits l r b t := by
  obtain ⟨m,k,hx,hx',hy,hy'⟩ := h
  have ex : phi * X (-m-k) (-m) = X m k := by
    unfold X
    push_cast
    nlinarith only [congrArg (fun s : ℝ => (m:ℝ)*s) phi_sq]
  have ey : -mid * Y (-m-k) (-m) = Y m k := by
    unfold Y
    push_cast
    rw [mid_eq]
    nlinarith only [congrArg (fun s : ℝ => (m:ℝ)*s) phi_sq]
  rw [← ex] at hx hx'
  rw [← ey] at hy hy'
  exact ⟨-m-k, -m, (mul_lt_mul_iff_right₀ phi_pos).mp hx,
    (mul_lt_mul_iff_right₀ phi_pos).mp hx',
    (mul_lt_mul_iff_right₀ mid_pos).mp (by linarith only [hy']),
    (mul_lt_mul_iff_right₀ mid_pos).mp (by linarith only [hy])⟩

theorem hit_aux (n : ℕ) {l r b t : ℝ} (hw : mid^n < r-l) (hw' : r-l ≤ phi)
    (hh : b < t) (ha : phi^3 < (r-l)*(t-b)) : Hits l r b t := by
  induction n generalizing l r b t with
  | zero =>
    rw [pow_zero] at hw
    exact hit_normal hw hw' hh ha
  | succ n ih =>
    rcases lt_or_ge 1 (r-l) with hbig | hsmall
    · exact hit_normal hbig hw' hh ha
    apply unscale
    apply ih
    · have hmul := mul_lt_mul_of_pos_right hw phi_pos
      rw [pow_succ, mul_assoc, mid_mul_phi] at hmul
      linarith
    · linarith [mul_le_mul_of_nonneg_left hsmall phi_pos.le]
    · linarith [mul_lt_mul_of_pos_left hh mid_pos]
    · have he : (phi*r-phi*l)*(-mid*b - -mid*t) = (r-l)*(t-b) := by
        calc
          _ = (r-l)*(t-b)*(mid*phi) := by ring
          _ = _ := by rw [mid_mul_phi, mul_one]
      rwa [he]

theorem hit {l r b t : ℝ} (hw : l < r) (hw' : r-l ≤ 1)
    (hh : b < t) (ha : phi^3 < (r-l)*(t-b)) : Hits l r b t := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hw)
    (show mid < 1 by linarith [mid_eq, phi_bounds.2])
  exact hit_aux n hn (by linarith [phi_bounds.1]) hh ha

end Golden.Upper
end
end PartCoerciveUpperBox

/- Golden.CoerciveUpper -/
section PartCoerciveUpper
/-!
The endpoint rows of a vertical golden strip. This realizes Huang's
upper bound without an averaging argument. Row k has first coordinate
ceil(k phi) - k phi and second coordinate larger by k sqrt(5).
-/

noncomputable section
open scoped Classical
namespace Golden
namespace Upper

def height (N : ℕ) : ℝ := ((N : ℝ)+1)*Real.sqrt 5

def rowX (i : ℕ) : ℝ :=
  (⌈((i : ℝ)+1)*phi⌉ : ℤ) - ((i : ℝ)+1)*phi

def mark (N i : ℕ) : Pt :=
  (rowX i, (rowX i + ((i : ℝ)+1)*Real.sqrt 5) / height N)

def patch (N : ℕ) : Finset Pt := (Finset.range N).image (mark N)

theorem height_pos (N : ℕ) : 0 < height N :=
  mul_pos (by positivity) root5_pos

theorem row_bounds (i : ℕ) : 0 ≤ rowX i ∧ rowX i < 1 := by
  unfold rowX
  exact ⟨sub_nonneg.mpr (Int.le_ceil _), by linarith [Int.ceil_lt_add_one (((i:ℝ)+1)*phi)]⟩

theorem patch_square (N : ℕ) : InSquare (patch N) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  have hin : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
  have hpos := height_pos N
  obtain ⟨hx,hx'⟩ := row_bounds i
  unfold mark
  refine ⟨hx, hx'.le, div_nonneg (add_nonneg hx (by positivity)) hpos.le, ?_⟩
  apply (div_le_iff₀ hpos).mpr
  unfold height
  linarith [root5_bounds.1, mul_le_mul_of_nonneg_right hin root5_pos.le]

theorem mark_injective (N : ℕ) : Function.Injective (mark N) := by
  intro i j heq
  have hx : rowX i = rowX j := congrArg Prod.fst heq
  have hy : (rowX i + ((i:ℝ)+1)*Real.sqrt 5) / height N =
      (rowX j + ((j:ℝ)+1)*Real.sqrt 5) / height N := congrArg Prod.snd heq
  rw [hx] at hy
  have hmul := add_left_cancel ((div_left_inj' (height_pos N).ne').mp hy)
  have hi : (i:ℝ) + 1 = (j:ℝ) + 1 := mul_right_cancel₀ root5_pos.ne' hmul
  exact_mod_cast add_right_cancel hi

theorem patch_card (N : ℕ) : (patch N).card = N := by
  unfold patch
  rw [Finset.card_image_of_injective _ (mark_injective N), Finset.card_range]

theorem row_index {N : ℕ} {m k : ℤ} (hx : 0 < X m k) (hx' : X m k < 1)
    (hy : 0 < Y m k) (hy' : Y m k < height N) :
    ∃ i : ℕ, i < N ∧ (k:ℝ) = (i:ℝ)+1 := by
  rw [Y_eq] at hy hy'
  unfold height at hy'
  have hn : k < (N:ℤ)+1 := by
    have hreal : (k:ℝ) < (N:ℝ)+1 :=
      (mul_lt_mul_iff_left₀ root5_pos).mp (by linarith)
    exact_mod_cast hreal
  have hk : 0 < k := by
    by_contra! hbad
    rcases eq_or_lt_of_le hbad with hzero | hneg
    · subst k
      simp only [X, Int.cast_zero, zero_mul, sub_zero] at hx hx'
      have hm : (0:ℤ) < m := by exact_mod_cast hx
      have hm' : m < (1:ℤ) := by exact_mod_cast hx'
      omega
    · have hle : k ≤ (-1:ℤ) := by omega
      have hle' : (k:ℝ) ≤ -1 := by exact_mod_cast hle
      linarith [mul_le_mul_of_nonneg_right hle' root5_pos.le, root5_bounds.1]
  refine ⟨k.toNat - 1, by omega, ?_⟩
  have hh : k = ((k.toNat-1 : ℕ):ℤ) + 1 := by omega
  exact_mod_cast hh

theorem patch_contains {N : ℕ} {m k : ℤ} (hx : 0 < X m k) (hx' : X m k < 1)
    (hy : 0 < Y m k) (hy' : Y m k < height N) :
    (X m k, Y m k / height N) ∈ patch N := by
  obtain ⟨i, hi, hki⟩ := row_index hx hx' hy hy'
  have hceil : ⌈((i:ℝ)+1)*phi⌉ = m := by
    unfold X at hx hx'
    rw [hki] at hx hx'
    exact Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hex : rowX i = X m k := by unfold rowX X; rw [hceil, hki]
  refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
  unfold mark
  rw [hex, Y_eq, hki]

theorem vacant_bound {N : ℕ} {l r b t : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hb : 0 ≤ b) (hbt : b < t) (ht : t ≤ 1) (hv : Vacant (patch N) l r b t) :
    (r-l)*(t-b) ≤ gamma / ((N:ℝ)+1) := by
  by_contra! hbad
  have hpos := height_pos N
  have hs := root5_pos
  have hbase : 0 < (N:ℝ)+1 := by positivity
  have hA : phi^3 < (r-l)*(t*height N - b*height N) := by
    rw [volume, ← sub_mul, ← mul_assoc, height, ← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hbase).mp hbad) hs
  obtain ⟨m,k,hx,hx',hy,hy'⟩ := hit hlr (by linarith)
    (mul_lt_mul_of_pos_right hbt hpos) hA
  have hy0 := (mul_nonneg hb hpos.le).trans_lt hy
  have hy1 := hy'.trans_le (mul_le_of_le_one_left hpos.le ht)
  exact hv _ (patch_contains (hl.trans_lt hx) (hx'.trans_le hr) hy0 hy1) hx hx'
    ((lt_div_iff₀ hpos).mpr hy) ((div_lt_iff₀ hpos).mpr hy')

theorem patch_bound (N : ℕ) : disp (patch N) ≤ gamma / ((N : ℝ)+1) := by
  obtain ⟨x, hx, _⟩ := positive_area (patch N)
  apply csSup_le ⟨x,hx⟩
  rintro _ ⟨l,r,b,t,hl,hlr,hr,hb,hbt,ht,hv,rfl⟩
  exact vacant_bound hl hlr hr hb hbt ht hv

end Upper

/-- The upper half of Huang's Corollary 1.4, with explicit points. -/
theorem d_upper (N : ℕ) : ((N:ℝ)+1)*d N ≤ gamma := by
  have hd := d_le_disp (Upper.patch_square N)
  rw [Upper.patch_card] at hd
  exact (le_div_iff₀' (show 0 < (N:ℝ)+1 by positivity)).mp (hd.trans (Upper.patch_bound N))

theorem nd_upper {N : ℕ} (hn : 0 < N) : (N : ℝ) * d N ≤ gamma := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  apply (le_div_iff₀' hpos).mp
  exact ((le_div_iff₀' (show 0 < (N:ℝ)+1 by positivity)).mpr (d_upper N)).trans
    (div_le_div_of_nonneg_left gamma_pos.le hpos (by linarith))

end Golden
end
end PartCoerciveUpper

/- Golden.SweepCriticalPower -/
section PartSweepCriticalPower
noncomputable section
namespace Golden.Sweep
variable {P : Finset Pt} {a C : ℝ} {N : ℕ}

theorem critical_generic (hC : 4 ≤ C) (h : CriticalStep C) (hP : Generic P)
    (ha : disp P ≤ a) : gamma - C * Real.sqrt a ≤ (P.card:ℝ)*a := by
  have hC' : 0 < C := by linarith
  suffices hmain : ∀ n : ℕ, ∀ Q : Finset Pt, Q.card = n → Generic Q →
      ∀ b : ℝ, disp Q ≤ b → gamma - C*Real.sqrt b ≤ (Q.card:ℝ)*b from
    hmain _ P rfl hP a ha
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hcard hQ b hb
    have hb' := (disp_pos Q).trans_le hb
    rcases le_or_gt b (1/2) with hb₁ | hb₁
    · by_contra! hbad
      have hsmall : (Q.card:ℝ)*b ≤ gamma :=
        hbad.le.trans (sub_le_self _ (mul_nonneg hC'.le (Real.sqrt_nonneg _)))
      apply hbad.not_ge
      apply h hQ hb' hb₁ hb hsmall
      apply deficit_of_smaller hQ hb hC' hbad
      intro R hr
      exact ih R.card (hr.trans_eq hcard) R rfl
    · have hs : 1/2 ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by linarith)
      have hprod : 4*(1/2) ≤ C * Real.sqrt b :=
        mul_le_mul hC hs (by norm_num) hC'.le
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q.card) hb'.le, gamma_bounds.2]

/-- The perturbed configurations only require the analytic estimate at
strictly larger area bounds. Passage to the original bound is continuous. -/
theorem critical_square (hC : 4 ≤ C) (h : CriticalStep C) (hP : InSquare P)
    (ha : disp P ≤ a) : gamma - C * Real.sqrt a ≤ (P.card:ℝ)*a := by
  have hcont : Continuous (fun b : ℝ => (P.card:ℝ)*b + C*Real.sqrt b) :=
    (continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_sqrt)
  rw [sub_le_iff_le_add]
  refine ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi a) (x := a)) ?_
  apply eventually_nhdsWithin_of_forall
  intro b hb
  obtain ⟨Q,hQ,hcard,hdisp⟩ := generic_approx hP (sub_pos.mpr (show a < b from hb))
  have hq := critical_generic (a := b) hC h hQ (by linarith)
  rw [hcard] at hq
  exact sub_le_iff_le_add.mp hq

theorem critical_gap (hC : 4 ≤ C) (h : CriticalStep C) (hn : 0 < N) :
    gamma - (N:ℝ) * d N ≤ C * Real.sqrt (gamma / (N:ℝ)) := by
  have hpos : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hC' : 0 < C := by linarith
  rw [sub_le_comm, le_mul_d_iff hn]
  intro Q hQ hc
  rcases le_or_gt (disp Q) (gamma / (N:ℝ)) with hq | hq
  · have hg := critical_generic hC h hQ (le_refl (disp Q))
    rw [hc] at hg
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hq) hC'.le) gamma).trans hg
  · exact (sub_le_self _ (mul_nonneg hC'.le (Real.sqrt_nonneg _))).trans
      ((div_lt_iff₀' hpos).mp hq).le

theorem critical_sq (hC : 4 ≤ C) (h : CriticalStep C) (hn : 0 < N) :
    0 ≤ gamma - (N:ℝ) * d N ∧ (N:ℝ)*(gamma - (N:ℝ)*d N)^2 ≤ C^2*gamma := by
  have hpos : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hx := sub_nonneg.mpr (nd_upper hn)
  refine ⟨hx,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx
    (critical_gap hC h hn) 2) hpos.le).trans_eq ?_⟩
  rw [mul_pow, Real.sq_sqrt (div_pos gamma_pos hpos).le]
  field_simp

theorem critical_power (hC : 4 ≤ C) (h : CriticalStep C) : PowerClaim := by
  have hC' : 0 < C := by linarith
  exact ⟨2,by decide,C^2*gamma,mul_pos (pow_pos hC' _) gamma_pos,1,
    fun _ hn => critical_sq hC h hn⟩

end Golden.Sweep
end
end PartSweepCriticalPower

/- Golden.Pair -/
section PartPair
noncomputable section
open MeasureTheory Set Real
namespace Golden.Pair

/-- The normalized length of the set of strip positions. -/
def tent (r p q x : ℝ) :=
  max 0 (min (min (p - r) (q - r)) (min (x - r) (1 - x)))

theorem tent_eq {r p q x : ℝ} (hp : r ≤ p) (hq : r ≤ q)
    (hs : p + q = 1 + r) (hx : r ≤ x) (hx' : x ≤ 1) :
    tent r p q x = max 0 (x - r) - max 0 (x - p) - max 0 (x - q) := by
  have hn : 0 ≤ min (min (p - r) (q - r)) (min (x - r) (1 - x)) :=
    le_min (le_min (sub_nonneg.mpr hp) (sub_nonneg.mpr hq))
      (le_min (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'))
  rw [tent, max_eq_right hn, max_eq_right (sub_nonneg.mpr hx)]
  rcases le_total x p with h | h <;> rcases le_total x q with k | k
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr k),
      min_eq_left (show x - r ≤ 1 - x by linarith), min_eq_right (le_min (by linarith) (by linarith))]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr k),
      min_eq_right (show q - r ≤ p - r by linarith), min_eq_left (le_min (by linarith) (by linarith))]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr k),
      min_eq_left (show p - r ≤ q - r by linarith), min_eq_left (le_min (by linarith) (by linarith))]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr k),
      min_eq_right (show 1 - x ≤ x - r by linarith),
      min_eq_right (le_min (by linarith) (by linarith))]
    linarith

theorem integral_hinge (g : ℝ → ℝ) (hg : Continuous g)
    {r z : ℝ} (hr : 0 < r) (hrz : r ≤ z) (hz : z ≤ 1) :
    (∫ y in log r..0, max 0 (exp y - z) * g y) =
      ∫ y in log z..0, (exp y - z) * g y := by
  have hz₀ := hr.trans_le hrz
  have hc : Continuous (fun y => max 0 (exp y - z) * g y) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (log r) (log z)) (hc.intervalIntegrable (log z) 0)]
  have hzero : (∫ y in log r..log z, max 0 (exp y - z) * g y) = 0 := by
    calc
      _ = ∫ _y in log r..log z, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (log_le_log hr hrz)]
        intro y hy
        have he := exp_le_exp.mpr hy.2
        rw [exp_log hz₀] at he
        simp [max_eq_left (sub_nonpos.mpr he)]
      _ = 0 := by simp
  rw [hzero, zero_add]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (log_nonpos hz₀.le hz)]
  intro y hy
  have he := exp_le_exp.mpr hy.1
  rw [exp_log hz₀] at he
  simp [max_eq_right (sub_nonneg.mpr he)]

/-- Integrate all three moving hinges, including when their knots coincide. -/
theorem integral_tent (g : ℝ → ℝ) (hg : Continuous g)
    {r p q : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hp : r ≤ p) (hq : r ≤ q)
    (hs : p + q = 1 + r) :
    (∫ y in log r..0, tent r p q (exp y) * g y) =
    (∫ y in log r..0, (exp y - r) * g y) -
    (∫ y in log p..0, (exp y - p) * g y) -
    (∫ y in log q..0, (exp y - q) * g y) := by
  have hc (z : ℝ) : IntervalIntegrable (fun y => max 0 (exp y - z) * g y) volume (log r) 0 :=
    (show Continuous (fun y => max 0 (exp y - z) * g y) by fun_prop).intervalIntegrable _ _
  rw [← integral_hinge g hg hr le_rfl hr', ← integral_hinge g hg hr hp (by linarith),
      ← integral_hinge g hg hr hq (by linarith),
      ← intervalIntegral.integral_sub (hc r) (hc p),
      ← intervalIntegral.integral_sub ((hc r).sub (hc p)) (hc q)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (log_nonpos hr.le hr')]
  intro y hy
  have he := exp_le_exp.mpr hy.1
  rw [exp_log hr] at he
  simp only [tent_eq hp hq hs he (exp_le_one_iff.mpr hy.2)]
  ring

/-- Unit area ratio is the least favorable case. A shortfall in area
still pays the active-interval term, even if the tent is very flat. -/
theorem pay_le (F A B : ℝ → ℝ) (hF : Continuous F) (hA : Continuous A)
    (hB : Continuous B) (ha : ∀ y, 0 ≤ A y)
    {r p q u : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hu : u ≤ 1) :
    (∫ y in log r..0, u * tent r p q (exp y) * F y -
        tent r p q (exp y) * exp (-y) * A y - B y) ≤
      u * (∫ y in log r..0, tent r p q (exp y) * (F y - exp (-y) * A y)) -
        ∫ y in log r..0, B y := by
  have hc : Continuous (fun y => tent r p q (exp y)) := by unfold tent; fun_prop
  have h₁ : Continuous (fun y => u * tent r p q (exp y) * F y -
        tent r p q (exp y) * exp (-y) * A y - B y) := by fun_prop
  have h₂ : Continuous (fun y => u * (tent r p q (exp y) * (F y - exp (-y) * A y))) := by fun_prop
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₂.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on (log_nonpos hr.le hr')
    (h₁.intervalIntegrable _ _) ((h₂.sub hB).intervalIntegrable _ _)
  intro y _
  have he := mul_nonneg (sub_nonneg.mpr hu)
    (mul_nonneg (mul_nonneg (show 0 ≤ tent r p q (exp y) from le_max_left _ _)
      (exp_pos (-y)).le) (ha y))
  simp only [Pi.sub_apply]
  linarith only [he]

end Golden.Pair
end
end PartPair

/- Golden.SweepChange -/
section PartSweepChange
noncomputable section
open Real
namespace Golden.Sweep

variable {P : Finset Pt} {a τ : ℝ} {f A B : ℝ → ℝ} {e : Edge}

/-- Normalize the entire residence-time tent, including every knot. -/
theorem T_scale (hH : 0 < H P e) (x : ℝ) :
    T P e (H P e * x) = H P e *
      Pair.tent (v e / H P e) ((v e + D P e) / H P e) ((v e + U P e) / H P e) x := by
  unfold T Pair.tent
  rw [mul_max_of_nonneg _ _ hH.le, mul_zero, mul_min_of_nonneg _ _ hH.le,
      mul_min_of_nonneg _ _ hH.le, mul_min_of_nonneg _ _ hH.le]
  simp only [mul_sub, mul_div_cancel₀ _ hH.ne', add_sub_cancel_left, mul_one]

/-- Translation y = log(s / H) expresses the dimensional contribution in
the variables of the single-pair estimate. No regularity hypotheses on
the three weights are needed for translation. -/
theorem cost_change (hP : Generic P) (he : e ∈ edges P) (hτ : 0 < τ) :
    cost P a τ f A B e =
      let r := v e / H P e
      let p := (v e + D P e) / H P e
      let q := (v e + U P e) / H P e
      let t₀ := log (H P e / τ)
      let u := w e * H P e / a
      ∫ y in log r..0, u * Pair.tent r p q (exp y) * f (t₀ + y) -
        Pair.tent r p q (exp y) * exp (-y) * A (t₀ + y) - B (t₀ + y) := by
  obtain ⟨_,hv,hd,hu,hH,_,_⟩ := edge_bounds hP he
  have hh : 0 < H P e := by linarith
  let t₀ := log (H P e / τ)
  let r := v e / H P e
  let g := fun t => w e / a * T P e (τ * exp t) * f t -
    T P e (τ * exp t) / (τ * exp t) * A t - B t
  have hlow : t₀ + log r = log (v e / τ) := by
    unfold t₀ r
    rw [log_div hh.ne' hτ.ne', log_div hv.ne' hh.ne', log_div hv.ne' hτ.ne']
    ring
  have hshift : cost P a τ f A B e = ∫ y in log r..0, g (t₀ + y) := by
    rw [intervalIntegral.integral_comp_add_left g t₀, hlow, add_zero]
    rfl
  rw [hshift]
  apply intervalIntegral.integral_congr
  intro y _
  have hscale : τ * exp (t₀ + y) = H P e * exp y := by
    rw [exp_add, ← mul_assoc, show exp t₀ = H P e / τ from exp_log (div_pos hh hτ),
        mul_div_cancel₀ _ hτ.ne']
  dsimp only [g]
  rw [hscale, T_scale hh, mul_div_mul_left _ _ hh.ne', exp_neg]
  simp only [t₀, div_eq_mul_inv]
  ring

end Golden.Sweep
end
end PartSweepChange

/- Golden.SweepRationalBounds -/
section PartSweepRationalBounds
/-! Coefficientwise comparison on the positive half-line. -/

noncomputable section
namespace Golden.Fast

set_option maxHeartbeats 2200000 in
private theorem nf_extra (x : ℝ) :
    nf x * ((x+phi^4)^2 * (x+phi^5)^2) =
      (26139708 + 42294936*phi) +
      (66977928 + 108372564*phi)*x +
      (73934348 + 119628288*phi)*x^2 +
      (45772680 + 74061752*phi)*x^3 +
      (17374504 + 28112538*phi)*x^4 +
      (4163564 + 6736788*phi)*x^5 +
      (626596 + 1013854*phi)*x^6 +
      (56988 + 92208*phi)*x^7 +
      (2844 + 4602*phi)*x^8 +
      (60 + 96*phi)*x^9 := by
  rw [unit_pair_sq]
  unfold nf
  linear_combination (18914880 + 48465600*x + 53499760*x^2 + 33120944*x^3 + 12568544*x^4 + 3004696*x^5 + 447048*x^6 + 38688*x^7 + 1536*x^8) * phi_sq

set_option maxHeartbeats 1200000 in
theorem nf_plus_na {x : ℝ} (hx : 0 < x) :
    - na x ≤ nf x * ((x+phi^4)^2 * (x+phi^5)^2) := by
  have hp := phi_pos
  apply sub_nonneg.mp
  suffices hh : 0 ≤ (36124188 + 58450164*phi) +
      (90332362 + 146160832*phi)*x +
      (96958428 + 156882032*phi)*x^2 +
      (58034682 + 93902088*phi)*x^3 +
      (21109140 + 34155306*phi)*x^4 +
      (4781326 + 7736348*phi)*x^5 +
      (665928 + 1077494*phi)*x^6 +
      (54236 + 87756*phi)*x^7 +
      (2296 + 3714*phi)*x^8 +
      (36 + 60*phi)*x^9 by
    refine hh.trans_eq ?_
    rw [nf_extra]
    unfold na
    ring
  positivity

set_option maxHeartbeats 1200000 in
theorem nf_minus_na {x : ℝ} (hx : 0 < x) :
    na x ≤ nf x * ((x+phi^4)^2 * (x+phi^5)^2) := by
  have hp := phi_pos
  apply sub_nonneg.mp
  suffices hh : 0 ≤ (16155228 + 26139708*phi) +
      (43623494 + 70584296*phi)*x +
      (50910268 + 82374544*phi)*x^2 +
      (33510678 + 54221416*phi)*x^3 +
      (13639868 + 22069770*phi)*x^4 +
      (3545802 + 5737228*phi)*x^5 +
      (587264 + 950214*phi)*x^6 +
      (59740 + 96660*phi)*x^7 +
      (3392 + 5490*phi)*x^8 +
      (84 + 132*phi)*x^9 by
    refine hh.trans_eq ?_
    rw [nf_extra]
    unfold na
    ring
  positivity

set_option maxHeartbeats 1200000 in
theorem nf_left {x : ℝ} (hx : 0 < x) :
    nf x ≤ 256*df x := by
  have hp := phi_pos
  apply sub_nonneg.mp
  suffices hh : 0 ≤ (404308 + 654184*phi) +
      (1506576 + 2437692*phi)*x +
      (2445032 + 3956144*phi)*x^2 +
      (2268640 + 3670724*phi)*x^3 +
      (1326396 + 2146182*phi)*x^4 +
      (506820 + 820128*phi)*x^5 +
      (126720 + 204800*phi)*x^6 +
      (19968 + 32256*phi)*x^7 +
      (1536 + 3072*phi)*x^8 +
      256*x^9 by
    refine hh.trans_eq ?_
    unfold df nf
    ring
  positivity

set_option maxHeartbeats 1200000 in
theorem nf_right {x : ℝ} (hx : 0 < x) :
    x^4*nf x ≤ 256*df x := by
  have hp := phi_pos
  apply sub_nonneg.mp
  suffices hh : 0 ≤ (408832 + 661504*phi) +
      (1516032 + 2452992*phi)*x +
      (2452992 + 3969024*phi)*x^2 +
      (2272000 + 3676160*phi)*x^3 +
      (1322580 + 2140008*phi)*x^4 +
      (497424 + 804924*phi)*x^5 +
      (118760 + 191920*phi)*x^6 +
      (16608 + 26820*phi)*x^7 +
      (828 + 1926*phi)*x^8 +
      (4 + 96*(2-phi))*x^9 by
    refine hh.trans_eq ?_
    unfold df nf
    ring
  have hp2 : 0 < 2-phi := by linarith [phi_bounds.2]
  positivity

end Golden.Fast
end
end PartSweepRationalBounds

/- Golden.SweepRational -/
section PartSweepRational
/-! Positivity, domination and two-sided decay of the rational weights. -/

noncomputable section
namespace Golden.Fast

theorem abs_A (t : ℝ) : |A t| ≤ f t := by
  have hx := Real.exp_pos t
  have hp : 0 < phi+2 := by linarith [phi_pos]
  have hnum := abs_le.mpr (show
      -(nf (Real.exp t) * ((Real.exp t+phi^4)^2 * (Real.exp t+phi^5)^2)) ≤ na (Real.exp t) ∧
      na (Real.exp t) ≤ nf (Real.exp t) * ((Real.exp t+phi^4)^2 * (Real.exp t+phi^5)^2)
    from ⟨neg_le.mp (nf_plus_na hx), nf_minus_na hx⟩)
  apply (mul_le_mul_iff_right₀ hp).mp
  apply (mul_le_mul_iff_left₀ (da_pos hx)).mp
  rw [← abs_of_pos hp, ← abs_mul, ← abs_of_pos (da_pos hx), ← abs_mul,
    A_rat, abs_mul, abs_of_pos (sq_pos_of_pos hx), abs_of_pos hp, abs_of_pos (da_pos hx),
    da_factor, ← mul_assoc, f_rat, mul_assoc]
  exact mul_le_mul_of_nonneg_left hnum (sq_nonneg _)

theorem A_lower (t : ℝ) : -f t ≤ A t := (abs_le.mp (abs_A t)).1

theorem A_upper (t : ℝ) : A t ≤ f t := (abs_le.mp (abs_A t)).2

theorem f_decay (t : ℝ) :
    f t ≤ 256 * min (Real.exp (2*t)) (Real.exp (-2*t)) := by
  have hx := Real.exp_pos t
  have hd := df_pos hx
  have h : f t * df (Real.exp t) ≤ (Real.exp t)^2 * nf (Real.exp t) := by
    rw [← f_rat]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (f_pos t).le (by linarith [phi_pos])) hd.le
  have h₁ : f t ≤ 256 * (Real.exp t)^2 := by
    apply (mul_le_mul_iff_left₀ hd).mp
    exact h.trans ((mul_le_mul_of_nonneg_left (nf_left hx) (sq_nonneg _)).trans_eq (by ring))
  have h₂ : f t * (Real.exp t)^2 ≤ 256 := by
    apply (mul_le_mul_iff_left₀ hd).mp
    calc
      _ = (Real.exp t)^2 * (f t * df (Real.exp t)) := by ring
      _ ≤ (Real.exp t)^2 * ((Real.exp t)^2 * nf (Real.exp t)) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (Real.exp t)^4 * nf (Real.exp t) := by ring
      _ ≤ _ := nf_right hx
  rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, ← pow_two]
  rcases le_total ((Real.exp t)^2) ((Real.exp t)^2)⁻¹ with ha | ha
  · rw [min_eq_left ha]
    exact h₁
  · rw [min_eq_right ha, ← div_eq_mul_inv]
    exact (le_div_iff₀ (sq_pos_of_pos hx)).mpr h₂

theorem decay_explicit (t : ℝ) :
    |f t| + |A t| ≤ 512 * min (Real.exp (2*t)) (Real.exp (-2*t)) := by
  rw [abs_of_pos (f_pos t)]
  linarith only [abs_A t, f_decay t]

theorem decay : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ,
    |f t| + |A t| ≤ M * min (Real.exp (2*t)) (Real.exp (-2*t)) :=
  ⟨512, by norm_num, decay_explicit⟩

end Golden.Fast
end
end PartSweepRational

/- Golden.CoerciveCriticalPay -/
section PartCoerciveCriticalPay
/-! Area-ratio losses for the unit-slope kernel, allowing a signed A. -/

noncomputable section
namespace Golden.Fast
open Real

def J (t r p q u : ℝ) : ℝ :=
  ∫ y in log r..0, u * Pair.tent r p q (exp y) * f (t+y) -
    Pair.tent r p q (exp y) * exp (-y) * A (t+y) - B (t+y)

def tentF (t r p q : ℝ) : ℝ :=
  ∫ y in log r..0, Pair.tent r p q (exp y) * f (t+y)

theorem tentF_nonneg (t r p q : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ tentF t r p q := by
  exact intervalIntegral.integral_nonneg (log_nonpos hr.le hr1) fun y _ =>
    mul_nonneg (le_max_left _ _) (f_pos (t+y)).le

theorem J_eq (t r p q u : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : r ≤ p) (hq : r ≤ q) (hs : p+q=1+r) :
    J t r p q u = C t r - C t p - C t q - E t r - (1-u) * tentF t r p q := by
  have hf := continuous_f
  have ha := continuous_A
  have hb := continuous_B
  have ht : Continuous (fun y => Pair.tent r p q (exp y)) := by unfold Pair.tent; fun_prop
  have hg : Continuous (fun y => f (t+y) - exp (-y) * A (t+y)) := by fun_prop
  have hB : Continuous (fun y => B (t+y)) := by fun_prop
  have hx : Continuous (fun y => (1-u) * (Pair.tent r p q (exp y) * f (t+y))) := by fun_prop
  have htg : Continuous (fun y => Pair.tent r p q (exp y) * (f (t+y) - exp (-y) * A (t+y))) :=
    ht.mul hg
  have htgB : Continuous (fun y =>
      Pair.tent r p q (exp y) * (f (t+y) - exp (-y) * A (t+y)) - B (t+y)) :=
    htg.sub hB
  have hi := Pair.integral_tent _ hg hr hr1 hp hq hs
  rw [integral_C t r hr, integral_C t p (hr.trans_le hp), integral_C t q (hr.trans_le hq)] at hi
  unfold J tentF
  rw [← hi, ← integral_E t r, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (htg.intervalIntegrable _ _)
      (hB.intervalIntegrable _ _),
    ← intervalIntegral.integral_sub (htgB.intervalIntegrable _ _)
      (hx.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y _
  ring

theorem J_le (t r p q u : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : r ≤ p) (hq : r ≤ q) (hs : p+q=1+r) (hu1 : u ≤ 1) :
    J t r p q u ≤ C t r - C t p - C t q - E t r := by
  rw [J_eq t r p q u hr hr1 hp hq hs]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hu1) (tentF_nonneg t r p q hr hr1))

/-- On the central range the area term controls the whole tent contribution,
even when A takes negative values. -/
theorem J_bound (t r p q u : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hu1 : u ≤ 1) (hrho : rho/2 ≤ r) :
    J t r p q u ≤ 11 * tentF t r p q - E t r := by
  have hf := continuous_f
  have ha := continuous_A
  have hb := continuous_B
  have ht : Continuous (fun y => Pair.tent r p q (exp y)) := by unfold Pair.tent; fun_prop
  have hB : Continuous (fun y => B (t+y)) := by fun_prop
  have hx : Continuous (fun y => 11 * (Pair.tent r p q (exp y) * f (t+y))) := by fun_prop
  have hj : Continuous (fun y => u * Pair.tent r p q (exp y) * f (t+y) -
      Pair.tent r p q (exp y) * exp (-y) * A (t+y) - B (t+y)) := by fun_prop
  unfold J tentF
  rw [← integral_E t r, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hx.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on (log_nonpos hr.le hr1)
    (hj.intervalIntegrable _ _) ((hx.sub hB).intervalIntegrable _ _)
  intro y hy
  have hxy := exp_le_exp.mpr hy.1
  rw [exp_log hr] at hxy
  have h10 : exp (-y) ≤ 10 := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos y)]
    linarith only [rho_bounds.1, hrho, hxy]
  have hT : 0 ≤ Pair.tent r p q (exp y) := le_max_left _ _
  have hf0 := mul_nonneg hT (f_pos (t+y)).le
  have ha' := mul_le_mul_of_nonneg_left (A_lower (t+y)) (mul_nonneg hT (exp_pos (-y)).le)
  have hm := mul_le_mul_of_nonneg_left h10 hf0
  have hn := mul_le_mul_of_nonneg_right hu1 hf0
  simp only [Pi.sub_apply]
  linarith only [ha',hm,hn]

theorem J_area (t r p q u : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : r ≤ p) (hq : r ≤ q) (hs : p+q=1+r) (_hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hshape : C t r - 2*C t ((1+r)/2) - E t r ≤ 0)
    (hrho : rho/2 ≤ r) {b : ℝ} (_hb : 0 < b)
    (he : b ≤ E t r) (hsmall : -J t r p q u < b/2) :
    (1-u)*b/22 ≤ -J t r p q u := by
  have hbnd := J_bound t r p q u hr hr1 hu1 hrho
  have hten : b/22 ≤ tentF t r p q := by linarith only [he, hsmall, hbnd]
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr hu1
  have hgain := mul_le_mul_of_nonneg_left hten hu'
  have hmax := off_axis t hr hp hq hs hshape
  rw [J_eq t r p q u hr hr1 hp hq hs]
  linarith only [hgain, hmax]

end Golden.Fast
end
end PartCoerciveCriticalPay

/- Golden.Critical -/
section PartCritical
noncomputable section
open Real

namespace Golden.Fast

theorem shape (t : ℝ) {r p q : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hp : r ≤ p)
    (hq : r ≤ q) (hs : p+q=1+r) : C t r - C t p - C t q - E t r ≤ 0 :=
  off_axis t hr hp hq hs (symmetric t r hr hr1)

theorem pay (t : ℝ) {r p q u : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : r ≤ p) (hq : r ≤ q) (hs : p+q=1+r) (hu : u ≤ 1) :
    (∫ y in log r..0, u * Pair.tent r p q (exp y) * f (t + y) -
      Pair.tent r p q (exp y) * exp (-y) * A (t + y) - B (t + y)) ≤ 0 := by
  exact (J_le t r p q u hr hr1 hp hq hs hu).trans (shape t hr hr1 hp hq hs)

open Sweep in
theorem nonpos {P : Finset Pt} {a τ : ℝ} (hP : Generic P) (ha : disp P ≤ a)
    (ht : 0 < τ) (e : Edge) (he : e ∈ edges P) : cost P a τ f A B e ≤ 0 := by
  obtain ⟨hw,hv,hd,hu,heq,_,harea⟩ := edge_bounds hP he
  have hh : 0 < H P e := by linarith
  have ha' := (disp_pos P).trans_le ha
  rw [cost_change hP he ht]
  refine pay _ (div_pos hv hh) ((div_le_one hh).mpr (by linarith))
    (div_le_div_of_nonneg_right (by linarith) hh.le)
    (div_le_div_of_nonneg_right (by linarith) hh.le) ?_
    ((div_le_one ha').mpr (harea.trans ha))
  field_simp
  linarith

theorem step : ∃ K : ℝ, 4 ≤ K ∧ Sweep.CriticalStep K := by
  obtain ⟨M,hM,h⟩ := decay
  obtain ⟨hfp,hfn,hAp,hAn⟩ := fast_decay hM h
  exact Sweep.signed_step zero_lt_one integrable_f integrable_A integrable_B
    (fun t => (f_pos t).le) (fun t => (B_pos t).le) integral_f
    (by rw [integral_A, mul_one]) (by rw [integral_B, mul_one]) hfp hfn hAp hAn
    (fun hP ha hd => nonpos hP hd (sqrt_pos.mpr ha))

end Golden.Fast

namespace Golden

theorem root_gap : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    0 ≤ gamma - (N:ℝ)*d N ∧ (N:ℝ)*(gamma-(N:ℝ)*d N)^2 ≤ C := by
  obtain ⟨K,hK,h⟩ := Fast.step
  have h₀ : 0 < K := by linarith
  exact ⟨K^2*gamma, mul_pos (sq_pos_of_pos h₀) gamma_pos,
    fun _ hn => Sweep.critical_sq hK h hn⟩

theorem fast_power : PowerClaim := by
  obtain ⟨K,hK,h⟩ := Fast.step
  exact Sweep.critical_power hK h

end Golden
end
end PartCritical

/- Golden.WeightsUnitAxisBounds -/
section PartWeightsUnitAxisBounds
/-! Monotonicity and growth of the common denominator. -/

noncomputable section
namespace Golden.Fast

theorem dAx_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : dAx x ≤ dAx y := by
  have hp := phi_pos
  unfold dAx
  gcongr

theorem dAx_scale {x : ℝ} (hx : 1 ≤ x) : dAx x ≤ dAx 1 * x ^ 8 := by
  have hp := phi_pos
  have hx₀ : 0 ≤ x := le_trans zero_le_one hx
  have h₁ : x ≤ x ^ 8 := by
    simpa using pow_le_pow_right₀ hx (show 1 ≤ (8 : ℕ) by decide)
  have h₀ : 1 ≤ x ^ 8 := one_le_pow₀ hx
  simp only [dAx, one_pow, mul_one]
  conv_rhs => rw [add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, one_mul]
  gcongr <;> norm_num
  exact le_mul_of_one_le_right (by positivity) h₀

end Golden.Fast
end
end PartWeightsUnitAxisBounds

/- Golden.RigidAxisStrict -/
section PartRigidAxisStrict
/-! Equality on the open symmetric axis forces the golden ratio. -/

noncomputable section
namespace Golden.Fast

theorem AxisSigns.strict_middle {t : ℝ} (hs : AxisSigns t) {r : ℝ}
    (hr : rho < r) (hr' : r ≤ 8/15) : axisValue t r < 0 := by
  obtain ⟨x,hx,hx',he⟩ := axis_mean t rho_pos hr
  rw [axisValue_rho,sub_zero] at he
  have hn := hs.middle x hx (hx'.le.trans hr')
  rw [he] at hn
  by_contra! h
  exact hn.not_ge (div_nonneg h (sub_nonneg.mpr hr.le))

theorem AxisSigns.strict {t : ℝ} (hs : AxisSigns t)
    (hp : ∀ x y : ℝ, 8/15 ≤ x → x < y → y ≤ 1 →
      0 < axisSlope t x → 0 < axisSlope t y)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) (hne : r ≠ rho) :
    axisValue t r < 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨x,hx,hx',he⟩ := axis_mean t hr h
    have hpos := hs.left x (hr.trans hx) hx'
    rw [he,axisValue_rho] at hpos
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp hpos)
  rcases le_or_gt r (8/15) with hsmall | hlarge
  · exact hs.strict_middle h hsmall
  by_contra! hn
  have hzero := le_antisymm (hs.nonpos r hr hr'.le) hn
  have ha : rho < 8/15 := by linarith only [rho_bounds.2]
  have hb := hs.strict_middle ha (le_refl _)
  obtain ⟨x,hx,hx',he⟩ := axis_mean t (rho_pos.trans ha) hlarge
  obtain ⟨y,hy,hy',he'⟩ := axis_mean t hr hr'
  rw [hzero] at he
  rw [axisValue_one,hzero,sub_self,zero_div] at he'
  have hpos : 0 < axisSlope t x := (div_pos (sub_pos.mpr hb)
    (sub_pos.mpr hlarge)).trans_eq he.symm
  exact (hp x y hx.le (hx'.trans hy) hy'.le hpos).ne he'.symm

theorem axis_strict (D : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (hD : ∀ x : ℝ, 0 < x → 0 < D x)
    (hQ : ∀ u v : ℝ, 0 < u → 0 ≤ v → 0 < Q (16*u) (23*u+v))
    (hmono : ∀ u v w : ℝ, 0 < u → 0 ≤ v → v ≤ w →
      Q (16*u+2*w) (23*u+w) ≤ Q (16*u+2*v) (23*u+v))
    (t : ℝ)
    (hfac : ∀ r : ℝ, 0 < r → r ≤ 1 →
      let x := Real.exp t * r
      let y := Real.exp t * ((1+r)/2)
      (phi+2)*D x*D y*(C' t r - C' t ((1+r)/2) + B (t + Real.log r) / r) =
        (y-phi^2*x)*Q x y)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) (hne : r ≠ rho) :
    C t r - 2*C t ((1+r)/2) - E t r < 0 := by
  apply (axis_signs D Q hD hQ hmono t hfac).strict _ r hr hr' hne
  intro x y hx hxy hy hs
  have hx' : rho < x := by linarith only [hx,rho_bounds.2]
  have hx0 := rho_pos.trans hx'
  have hy0 := hx0.trans hxy
  let z := Real.exp t
  have hz : 0 < z := Real.exp_pos t
  let den := fun s : ℝ => (phi+2)*D (z*s)*D (z*((1+s)/2))
  have hd (s : ℝ) (hs : 0 < s) : 0 < den s :=
    mul_pos (mul_pos (by linarith only [phi_pos]) (hD _ (mul_pos hz hs)))
      (hD _ (by positivity))
  have he (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      den s * axisSlope t s =
      z*(phi^2-1/2)*(rho-s)*Q (z*s) (z*((1+s)/2)) := by
    rw [← axis_factor]
    exact hfac s hs hs'
  have hp := axis_factor_pos z hz
  have h := mul_pos (hd x hx0) hs
  rw [he x hx0 (hxy.le.trans hy)] at h
  have hq : Q (z*x) (z*((1+x)/2)) < 0 := by
    by_contra! hn
    exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg hp (sub_neg.mpr hx')).le hn)
  apply (mul_pos_iff_of_pos_left (hd y hy0)).mp
  rw [he y hy0 hy]
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg hp (sub_neg.mpr (hx'.trans hxy)))
    ((axis_second hmono hz hx hxy).trans_lt hq)

end Golden.Fast
end
end PartRigidAxisStrict

/- Golden.RigidAxisCompact -/
section PartRigidAxisCompact
/-! A uniform gap off the golden ratio, including the open end r = 0. -/

noncomputable section
namespace Golden.Fast

theorem axisValue_cont {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun z : ℝ × ℝ => axisValue z.1 z.2) p := by
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_h t).continuousAt
  have hj : Continuous j := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_j t).continuousAt
  have hh0 : Continuous h0 := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_h0 t).continuousAt
  have hj0 : Continuous j0 := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_j0 t).continuousAt
  have hk0 : Continuous k0 := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_k0 t).continuousAt
  unfold axisValue C E dH dJ dK
  fun_prop (disch := positivity)

theorem AxisSigns.left_tail {t : ℝ} (hs : AxisSigns t) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ rho/2) : axisValue t r ≤ axisValue t (rho/2) := by
  rcases hr'.eq_or_lt with h|h
  · exact le_of_eq (congrArg (axisValue t) h)
  obtain ⟨x,hx,hx',he⟩ := axis_mean t hr h
  have hpos := hs.left x (hr.trans hx) (hx'.trans (half_lt_self rho_pos))
  rw [he] at hpos
  exact (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp hpos)).le

theorem axis_uniform (hs : ∀ t : ℝ, AxisSigns t)
    (hstrict : ∀ t r : ℝ, 0 < r → r < 1 → r ≠ rho →
      C t r - 2*C t ((1+r)/2) - E t r < 0)
    (d K ε : ℝ) (hd : 0 < d) (hK : 0 < K) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ t r : ℝ, d ≤ Real.exp t → Real.exp t ≤ K →
      0 < r → r ≤ 1-d → ε ≤ |r-rho| → axisValue t r ≤ -b := by
  let a := min d (1/4)
  let e := min ε (rho/2)
  have ha : 0 < a := lt_min hd (by norm_num)
  have he : 0 < e := lt_min hε (half_pos rho_pos)
  let T : Set (ℝ × ℝ) := (Set.Icc (Real.log d) (Real.log K) ×ˢ
    Set.Icc (rho/2) (1-a)) ∩ {p | e ≤ |p.2-rho|}
  have hcomp : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_snd.sub continuous_const).abs)
  have hc : ContinuousOn (fun z : ℝ × ℝ => axisValue z.1 z.2) T :=
    fun _ hp => (axisValue_cont ((half_pos rho_pos).trans_le hp.1.2.1)).continuousWithinAt
  have hbound : ∃ b : ℝ, 0 < b ∧ ∀ p ∈ T, axisValue p.1 p.2 ≤ -b := by
    by_cases hn : T.Nonempty
    · obtain ⟨p,hp,hmax⟩ := hcomp.exists_isMaxOn hn hc
      have hlo := (half_pos rho_pos).trans_le hp.1.2.1
      have hhi := hp.1.2.2.trans_lt (sub_lt_self 1 ha)
      have hne : p.2 ≠ rho := sub_ne_zero.mp (abs_pos.mp (he.trans_le hp.2))
      have hneg : axisValue p.1 p.2 < 0 := hstrict _ _ hlo hhi hne
      refine ⟨-axisValue p.1 p.2,neg_pos.mpr hneg,?_⟩
      intro z hz
      rw [neg_neg]
      exact hmax hz
    exact ⟨1, one_pos, fun p hp => (hn ⟨p,hp⟩).elim⟩
  obtain ⟨b,hb,hb'⟩ := hbound
  refine ⟨b,hb,?_⟩
  intro t r ht ht' hr hr' hdist
  have hmem : t ∈ Set.Icc (Real.log d) (Real.log K) := by
    constructor
    · apply Real.exp_le_exp.mp
      rwa [Real.exp_log hd]
    · apply Real.exp_le_exp.mp
      rwa [Real.exp_log hK]
  rcases le_total (rho/2) r with hlo | hsmall
  · exact hb' (t,r) ⟨⟨hmem,hlo,hr'.trans (sub_le_sub_left (min_le_left _ _) _)⟩,
      (min_le_left _ _).trans hdist⟩
  have hhi : rho/2 ≤ 1-a := by
    have ha' : a ≤ 1/4 := min_le_right _ _
    linarith only [ha',rho_bounds.2]
  have hsep : e ≤ |rho/2-rho| :=
    (min_le_right _ _).trans ((show rho/2 ≤ -(rho/2-rho) by linarith).trans (neg_le_abs _))
  exact ((hs t).left_tail hr hsmall).trans
    (hb' (t,rho/2) ⟨⟨hmem,le_refl _,hhi⟩,hsep⟩)

theorem axis_uniform_of_factor (D : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (hD : ∀ x : ℝ, 0 < x → 0 < D x)
    (hQ : ∀ u v : ℝ, 0 < u → 0 ≤ v → 0 < Q (16*u) (23*u+v))
    (hmono : ∀ u v w : ℝ, 0 < u → 0 ≤ v → v ≤ w →
      Q (16*u+2*w) (23*u+w) ≤ Q (16*u+2*v) (23*u+v))
    (hfac : ∀ t r : ℝ, 0 < r → r ≤ 1 →
      let x := Real.exp t * r
      let y := Real.exp t * ((1+r)/2)
      (phi+2)*D x*D y*(C' t r - C' t ((1+r)/2) + B (t + Real.log r) / r) =
        (y-phi^2*x)*Q x y)
    (d K ε : ℝ) (hd : 0 < d) (hK : 0 < K) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ t r : ℝ, d ≤ Real.exp t → Real.exp t ≤ K →
      0 < r → r ≤ 1-d → ε ≤ |r-rho| → axisValue t r ≤ -b :=
  axis_uniform (fun t => axis_signs D Q hD hQ hmono t (hfac t))
    (fun t => axis_strict D Q hD hQ hmono t (hfac t)) d K ε hd hK hε

end Golden.Fast
end
end PartRigidAxisCompact

/- Golden.Slope -/
section PartSlope
noncomputable section
open Real
namespace Golden.Fast

theorem Q_low {z r : ℝ} (hz : 0 < z) (hr : 0 < r) (hr' : r ≤ rho) :
    (z/4)^8 ≤ Qax (z*r) (z*((1+r)/2)) := by
  have hv : z/4 ≤ z*(8-15*r)/16 := by
    have hh : 4 ≤ 8-15*r := by linarith [rho_bounds.2]
    linarith only [mul_le_mul_of_nonneg_left hh hz.le]
  have h := Qax_eighth (z*r/16) (z*(8-15*r)/16) (by positivity)
    ((by positivity : 0 ≤ z/4).trans hv)
  rw [show 16*(z*r/16) = z*r by ring,
    show 23*(z*r/16)+z*(8-15*r)/16 = z*((1+r)/2) by ring] at h
  exact (pow_le_pow_left₀ (by positivity) hv _).trans h

theorem slope_low (d K ε : ℝ) (hd : 0 < d) (hK : 0 < K) (hε : 0 < ε) (hd1 : d ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t r : ℝ, d ≤ exp t → 0 < r → exp t * r ≤ K →
      r ≤ rho - ε → c * exp t ≤ axisSlope t r := by
  let M := (phi+2)*dAx K*dAx 1
  have hp := phi_pos
  have hM : 0 < M := mul_pos (mul_pos (by positivity) (dAx_pos hK)) (dAx_pos one_pos)
  have hph : 0 < phi^2-1/2 := by linarith [phi_sq]
  refine ⟨(phi^2-1/2)*ε*(d/4)^8/M, by positivity, ?_⟩
  intro t r hz hr hxr hεr
  have ht := exp_pos t
  have hr' : r ≤ rho := by linarith
  have hr1 : r ≤ 1 := by linarith [rho_bounds.2]
  let x := exp t * r
  let y := exp t * ((1+r)/2)
  have hx : 0 < x := mul_pos ht hr
  have hy : 0 < y := by unfold y; positivity
  have hy' : y ≤ exp t := mul_le_of_le_one_right ht.le (by linarith)
  have hden : 0 < (phi+2)*dAx x*dAx y :=
    mul_pos (mul_pos (by positivity) (dAx_pos hx)) (dAx_pos hy)
  have he : (phi+2)*dAx x*dAx y * axisSlope t r =
      exp t*(phi^2-1/2)*(rho-r)*Qax x y := by
    have eq := slope_certificate t r hr
    dsimp only at eq
    rw [axis_factor] at eq
    exact eq
  have hnum : exp t*(phi^2-1/2)*ε*(exp t/4)^8 ≤
      exp t*(phi^2-1/2)*(rho-r)*Qax x y :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (Q_low ht hr hr') (by positivity) (by have : 0 ≤ rho-r := sub_nonneg.mpr hr'; positivity)
  have hc : 1 ≤ exp t / d := (one_le_div hd).mpr hz
  have hyu : y ≤ exp t/d := hy'.trans (le_div_iff₀ hd |>.mpr (mul_le_of_le_one_right ht.le hd1))
  have hd' := (dAx_mono hy.le hyu).trans (dAx_scale hc)
  have hbd : (phi+2)*dAx x*dAx y ≤ M*(exp t/d)^8 := by
    unfold M
    rw [mul_assoc ((phi+2)*dAx K) (dAx 1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (dAx_mono hx.le hxr) (by positivity))
      hd' (dAx_pos hy).le (mul_pos (by positivity) (dAx_pos hK)).le
  apply le_of_mul_le_mul_left _ hden
  rw [he]
  refine (mul_le_mul_of_nonneg_right hbd (by positivity)).trans (le_trans ?_ hnum)
  exact le_of_eq (by field_simp)

theorem very_low (d K : ℝ) (hd : 0 < d) (hK : 0 < K) :
    ∃ b : ℝ, 0 < b ∧ ∀ t r : ℝ, d ≤ exp t → 0 < r → exp t * r ≤ K →
      r ≤ rho/2 → axisValue t r ≤ -b := by
  let a := min d 1
  have ha : 0 < a := lt_min hd zero_lt_one
  have ha' : a ≤ 1 := min_le_right _ _
  have hr₀ := rho_pos
  have hr₁ := rho_bounds.2
  obtain ⟨c,hc,h⟩ := slope_low a (K+1) (rho/4) ha (by positivity) (by positivity) ha'
  let u := a * (rho/4)
  have hu : 0 < u := mul_pos ha (by positivity)
  have hu1 : u ≤ 1 := (mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ rho/4)).trans
    (by linarith)
  refine ⟨c*u,mul_pos hc hu,?_⟩
  intro t r ht hr hxr hr'
  have hz : 0 < exp t := exp_pos t
  have ha'' : a ≤ exp t := (min_le_left d 1).trans ht
  have hsmall : u / exp t ≤ rho/4 :=
    (div_le_iff₀ hz).mpr (by rw [mul_comm (rho/4)]; exact mul_le_mul_of_nonneg_right ha'' (by positivity))
  have ht' := div_pos hu hz
  obtain ⟨x,hx₁,hx₂,hx₃⟩ := axis_mean t hr (lt_add_of_pos_right r ht')
  have hx : exp t*x ≤ K+1 := by
    apply le_trans (mul_le_mul_of_nonneg_left hx₂.le hz.le)
    rw [mul_add, mul_div_cancel₀ _ hz.ne']
    exact add_le_add hxr hu1
  have hder := h t x ha'' (hr.trans hx₁) hx (by linarith)
  rw [hx₃, add_sub_cancel_left, le_div_iff₀ ht', mul_assoc, mul_div_cancel₀ _ hz.ne'] at hder
  have hg : axisValue t (r+u/exp t) ≤ 0 :=
    symmetric t _ (by positivity) (by linarith)
  linarith only [hder,hg]

end Golden.Fast
end
end PartSlope

/- Golden.WeightsUnitWindow -/
section PartWeightsUnitWindow
/-! Uniform positivity on a nondegenerate subinterval of an active window. -/

noncomputable section
namespace Golden.Fast
open Real

theorem E_uniform (K d : ℝ) (hK : 0 < K) (hd : 0 < d) (hj : ∀ t, 0 < B t) :
    ∃ b : ℝ, 0 < b ∧ ∀ t r : ℝ, 0 < r → exp t * r ≤ K → d ≤ exp t * (1-r) →
      b ≤ E t r := by
  have hm : StrictMono k0 := strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_k0 u).deriv]
    exact hj u
  have hk : Continuous k0 := continuous_iff_continuousAt.mpr fun u =>
    (hasDerivAt_k0 u).continuousAt
  let g (x : ℝ) := k0 (log (x + d)) - k0 (log (x + d / 2))
  have hc : ContinuousOn g (Set.Icc 0 K) := by
    intro x hx
    have hx₀ := hx.1
    apply ContinuousAt.continuousWithinAt
    exact (hk.continuousAt.comp ((continuousAt_id.add continuousAt_const).log
      (show x + d ≠ 0 by positivity))).sub
      (hk.continuousAt.comp ((continuousAt_id.add continuousAt_const).log
        (show x + d / 2 ≠ 0 by positivity)))
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr hK.le⟩ hc
  have hu₀ := hu.1
  refine ⟨g u, sub_pos.mpr (hm (log_lt_log (by positivity) (by linarith only [hd]))), ?_⟩
  intro t r hr hK' hd'
  have hx := mul_pos (exp_pos t) hr
  refine le_trans (hmin (show exp t * r ∈ Set.Icc 0 K from ⟨hx.le, hK'⟩)) ?_
  unfold E dK g
  have hu' : log (exp t * r + d) ≤ t := by
    apply exp_le_exp.mp
    rw [exp_log (by positivity)]
    linarith only [hd']
  have hl : t + log r ≤ log (exp t * r + d / 2) := by
    rw [← show log (exp t * r) = t + log r by rw [log_mul (exp_pos t).ne' hr.ne', log_exp]]
    exact log_le_log hx (le_add_of_nonneg_right (by positivity))
  exact sub_le_sub (hm.monotone hu') (hm.monotone hl)

end Golden.Fast
end
end PartWeightsUnitWindow

/- Golden.RigidAxisQuadratic -/
section PartRigidAxisQuadratic
/-! A uniform quadratic gap at the golden ratio on bounded physical scales. -/

noncomputable section
namespace Golden.Fast

/-- A derivative of the form a(x) (rho-x), a(x) ≥ c, gives a quadratic
gap by taking a mean-value point on the outer half of the interval. -/
theorem AxisSigns.quadratic_near {t c : ℝ} (hs : AxisSigns t) (hc : 0 < c)
    (hslope : ∀ x : ℝ, rho/2 ≤ x → x ≤ 8/15 →
      ∃ a : ℝ, c ≤ a ∧ axisSlope t x = a*(rho-x))
    (r : ℝ) (hr : rho/2 ≤ r) (hr' : r ≤ 8/15) :
    axisValue t r ≤ -(c/4)*(r-rho)^2 := by
  have h0 := (half_pos rho_pos).trans_le hr
  have hρ : rho < 8/15 := by linarith only [rho_bounds.2]
  let m := (r+rho)/2
  have hm : 0 < m := half_pos (add_pos h0 rho_pos)
  have hv := hs.nonpos m hm (by unfold m; linarith)
  rcases lt_trichotomy r rho with h|h|h
  · have hrm : r < m := by unfold m; linarith
    obtain ⟨x,hx,hx',he⟩ := axis_mean t h0 hrm
    obtain ⟨a,ha,he'⟩ := hslope x (hr.trans hx.le) (by unfold m at hx'; linarith)
    rw [he',eq_div_iff (sub_pos.mpr hrm).ne'] at he
    have hb := mul_le_mul ha (show m-r ≤ rho-x by unfold m at *; linarith)
      (sub_nonneg.mpr hrm.le) (hc.le.trans ha)
    have hgap := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hrm.le)
    unfold m at hgap he hv
    linarith only [hgap,he,hv]
  · rw [h,axisValue_rho,sub_self]
    norm_num
  · have hmr : m < r := by unfold m; linarith
    obtain ⟨x,hx,hx',he⟩ := axis_mean t hm hmr
    obtain ⟨a,ha,he'⟩ := hslope x (by unfold m at hx; linarith only [hx,h,rho_pos])
      (hx'.le.trans hr')
    rw [he',eq_div_iff (sub_pos.mpr hmr).ne'] at he
    have hb := mul_le_mul ha (show r-m ≤ x-rho by unfold m at *; linarith)
      (sub_nonneg.mpr hmr.le) (hc.le.trans ha)
    have hgap := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hmr.le)
    unfold m at hgap he hv
    linarith only [hgap,he,hv]

private def axisDen (D : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (phi+2)*D (p.1*p.2)*D (p.1*((1+p.2)/2))

private def axisMultiplier (D : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1*(phi^2-1/2)*Q (p.1*p.2) (p.1*((1+p.2)/2)) / axisDen D p

private theorem axisDen_pos {D : ℝ → ℝ} (hD : ∀ x : ℝ, 0 < x → 0 < D x)
    {p : ℝ × ℝ} (hz : 0 < p.1) (hr : 0 < p.2) : 0 < axisDen D p :=
  mul_pos (mul_pos (by linarith only [phi_pos]) (hD _ (mul_pos hz hr)))
    (hD _ (by positivity))

private theorem axis_multiplier_lower (D : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (hD : ∀ x : ℝ, 0 < x → 0 < D x)
    (hQ : ∀ u v : ℝ, 0 < u → 0 ≤ v → 0 < Q (16*u) (23*u+v))
    (hcontD : Continuous D) (hcontQ : Continuous (fun p : ℝ × ℝ => Q p.1 p.2))
    (d K : ℝ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ z x : ℝ, d ≤ z → z ≤ K → rho/2 ≤ x → x ≤ 8/15 →
      c ≤ axisMultiplier D Q (z,x) := by
  let T := Set.Icc (d,rho/2) (K,(8:ℝ)/15)
  have hd' (p : ℝ × ℝ) (hp : p ∈ T) : 0 < axisDen D p :=
    axisDen_pos hD (hd.trans_le hp.1.1) ((half_pos rho_pos).trans_le hp.1.2)
  have hcont : ContinuousOn (axisMultiplier D Q) T := by
    have hq : Continuous (fun p : ℝ × ℝ => Q (p.1*p.2) (p.1*((1+p.2)/2))) :=
      hcontQ.comp (show Continuous (fun p : ℝ × ℝ => (p.1*p.2,p.1*((1+p.2)/2)))
        by fun_prop)
    have hden : Continuous (axisDen D) := by unfold axisDen; fun_prop
    exact ((continuous_fst.mul continuous_const).mul hq).continuousOn.div
      hden.continuousOn (fun p hp => (hd' p hp).ne')
  by_cases hn : T.Nonempty
  · obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn hn hcont
    have hz := hd.trans_le hp.1.1
    have hr := (half_pos rho_pos).trans_le hp.1.2
    have hq : 0 < Q (p.1*p.2) (p.1*((1+p.2)/2)) := by
      have hv : 0 ≤ p.1*(8-15*p.2)/16 := by
        have hv' : 0 ≤ 8-15*p.2 := by linarith only [hp.2.2]
        positivity
      have h := hQ (p.1*p.2/16) _ (by positivity) hv
      rwa [show 16*(p.1*p.2/16) = p.1*p.2 by ring,
        show 23*(p.1*p.2/16) + p.1*(8-15*p.2)/16 = p.1*((1+p.2)/2) by ring] at h
    refine ⟨axisMultiplier D Q p,div_pos (mul_pos (axis_factor_pos _ hz) hq) (hd' p hp),?_⟩
    exact fun z x hz hz' hx hx' => hmin (show (z,x) ∈ T from ⟨⟨hz,hx⟩,hz',hx'⟩)
  refine ⟨1,one_pos,?_⟩
  exact fun z x hz hz' hx hx' => (hn ⟨(z,x),⟨hz,hx⟩,hz',hx'⟩).elim

theorem axis_quadratic (D : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (hD : ∀ x : ℝ, 0 < x → 0 < D x)
    (hQ : ∀ u v : ℝ, 0 < u → 0 ≤ v → 0 < Q (16*u) (23*u+v))
    (hmono : ∀ u v w : ℝ, 0 < u → 0 ≤ v → v ≤ w →
      Q (16*u+2*w) (23*u+w) ≤ Q (16*u+2*v) (23*u+v))
    (hfac : ∀ t r : ℝ, 0 < r → r ≤ 1 →
      let x := Real.exp t * r
      let y := Real.exp t * ((1+r)/2)
      (phi+2)*D x*D y*(C' t r - C' t ((1+r)/2) + B (t + Real.log r) / r) =
        (y-phi^2*x)*Q x y)
    (hcontD : Continuous D) (hcontQ : Continuous (fun p : ℝ × ℝ => Q p.1 p.2))
    (d K : ℝ) (hd : 0 < d) (hK : 0 < K) :
    ∃ b : ℝ, 0 < b ∧ ∀ t r : ℝ, d ≤ Real.exp t → Real.exp t ≤ K →
      0 < r → r ≤ 1-d → axisValue t r ≤ -b*(r-rho)^2 := by
  obtain ⟨a,ha,far⟩ := axis_uniform_of_factor D Q hD hQ hmono hfac d K (rho/2)
    hd hK (half_pos rho_pos)
  obtain ⟨c,hc,lower⟩ := axis_multiplier_lower D Q hD hQ hcontD hcontQ d K hd
  refine ⟨min a (c/4),lt_min ha (by positivity),?_⟩
  intro t r ht ht' hr hr'
  rcases le_or_gt (rho/2) |r-rho| with hfar|hnear
  · have hsq : (r-rho)^2 ≤ 1 := by
      have h₁ : 0 ≤ 1-(r-rho) := by linarith only [hr',hd,rho_pos]
      have h₂ : 0 ≤ 1+(r-rho) := by linarith only [hr,rho_bounds.2]
      linarith only [mul_nonneg h₁ h₂]
    refine (far t r ht ht' hr hr' hfar).trans ?_
    rw [neg_mul,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (mul_le_of_le_one_right ha.le hsq)
  have h₁ : rho/2 ≤ r := by linarith only [(abs_lt.mp hnear).1]
  have h₂ : r ≤ 8/15 := by linarith only [(abs_lt.mp hnear).2,rho_bounds.2]
  have hs := axis_signs D Q hD hQ hmono t (hfac t)
  refine le_trans (hs.quadratic_near hc ?_ r h₁ h₂)
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _))
  intro x hx hx'
  refine ⟨_,lower (Real.exp t) x ht ht' hx hx',?_⟩
  have hx0 := (half_pos rho_pos).trans_le hx
  let p := (Real.exp t,x)
  have hp : 0 < axisDen D p := axisDen_pos hD (Real.exp_pos t) hx0
  apply mul_left_cancel₀ hp.ne'
  change axisDen D p * axisSlope t x = axisDen D p * (axisMultiplier D Q p * (rho-x))
  rw [← mul_assoc,axisMultiplier,mul_div_cancel₀ _ hp.ne']
  have eq : axisDen D p * axisSlope t x =
      (p.1*((1+p.2)/2)-phi^2*(p.1*p.2))*Q (p.1*p.2) (p.1*((1+p.2)/2)) :=
    hfac t x hx0 (by linarith)
  rw [eq,axis_factor]
  dsimp only [p]
  ring

end Golden.Fast
end
end PartRigidAxisQuadratic

/- Golden.Strong -/
section PartStrong
noncomputable section
open Real
namespace Golden.Fast

theorem cont_dAx : Continuous dAx := by unfold dAx; fun_prop

set_option maxHeartbeats 1600000 in
theorem cont_Qax : Continuous fun p : ℝ × ℝ => Qax p.1 p.2 := by
  unfold Qax part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13
  fun_prop

theorem band_axis (K d : ℝ) (hK : 0 < K) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ t r : ℝ, rho / 2 ≤ r → exp t * r ≤ K →
      d ≤ exp t * (1-r) → axisValue t r ≤ -c*(r-rho)^2 := by
  let M := K/(rho/2)
  have hr₀ := rho_pos
  have hM : 0 < M := by unfold M; positivity
  let b := min d (d/M)
  have hb : 0 < b := lt_min hd (by positivity)
  obtain ⟨c,hc,h⟩ := axis_quadratic dAx Qax (fun _ hx => dAx_pos hx) Qax_pos Qax_anti
    (fun t r hr _ => slope_certificate t r hr) cont_dAx cont_Qax b M hb hM
  refine ⟨c,hc,?_⟩
  intro t r hr hv hs
  have hz := exp_pos t
  have hr' := (half_pos hr₀).trans_le hr
  have hd' : d ≤ exp t := hs.trans (mul_le_of_le_one_right hz.le (by linarith))
  have hM' : exp t ≤ M := (le_div_iff₀ (half_pos hr₀)).mpr
    ((mul_le_mul_of_nonneg_left hr hz.le).trans hv)
  have hb' : b ≤ 1-r := by
    apply (min_le_right _ _).trans
    rw [div_le_iff₀ hM, mul_comm]
    exact hs.trans (mul_le_mul_of_nonneg_right hM' (nonneg_of_mul_nonneg_right (hd.le.trans hs) hz))
  exact h t r ((min_le_left _ _).trans hd') hM' hr' (by linarith)

theorem loss_quantitative (K d : ℝ) (hK : 0 < K) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ t r p q u : ℝ, 0 < r → r ≤ 1 → r ≤ p → r ≤ q → p+q=1+r →
    0 ≤ u → u ≤ 1 → exp t*r ≤ K → d ≤ exp t*(1-r) →
      c*((r-rho)^2+1-u) ≤ -J t r p q u := by
  obtain ⟨a,ha,hg⟩ := very_low d K hd hK
  obtain ⟨b,hb,hb'⟩ := band_axis K d hK hd
  obtain ⟨e,he,hE⟩ := E_uniform K d hK hd B_pos
  let c := min (min a b) (e/22)
  have hc : 0 < c := lt_min (lt_min ha hb) (by positivity)
  have ca : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have cb : c ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have ce : c ≤ e/22 := min_le_right _ _
  refine ⟨c/2,half_pos hc,?_⟩
  intro t r p q u hr hr1 hp hq hs hu hu1 hv hslack
  have hl := (J_le t r p q u hr hr1 hp hq hs hu1).trans (off_axis_max t r p q hr hp hq hs)
  have hZ := hE t r hr hv hslack
  have hsq : (r-rho)^2 ≤ 1 := by
    have hx : |r-rho| ≤ 1 := abs_le.mpr ⟨by linarith [rho_bounds.2], by linarith [rho_pos]⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h0 : c/2*((r-rho)^2+1-u) ≤ c := by
    nlinarith only [mul_le_mul_of_nonneg_left hsq hc.le, mul_nonneg hc.le hu]
  rcases le_total r (rho/2) with hlo | hhi
  · have hz : d ≤ exp t := hslack.trans (mul_le_of_le_one_right (exp_pos _).le (by linarith))
    have ha' := hg t r hz hr hv hlo
    apply h0.trans
    apply le_neg.mpr
    refine hl.trans (max_le ?_ ?_)
    · exact ha'.trans (neg_le_neg ca)
    · linarith
  · by_cases hsmall : -J t r p q u < e/2
    · have hu' := J_area t r p q u hr hr1 hp hq hs hu hu1 (symmetric t r hr hr1)
        hhi he hZ hsmall
      have hr' : c * (r-rho)^2 ≤ -J t r p q u := by
        apply le_neg.mpr
        refine hl.trans (max_le ?_ ?_)
        · apply (hb' t r hhi hv hslack).trans
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right (neg_le_neg cb) (sq_nonneg _)
        · linarith [mul_le_mul_of_nonneg_left hsq hc.le]
      have hcomp := mul_le_mul_of_nonneg_left ce (sub_nonneg.mpr hu1)
      linarith only [hr',hu',hcomp]
    · exact h0.trans (by linarith)

end Golden.Fast
end
end PartStrong

/- Golden.EnvelopeStrongPoint -/
section PartEnvelopeStrongPoint
noncomputable section
open MeasureTheory
namespace Golden.Sweep

variable {K a τ s : ℝ} {P : Finset Pt} {f A B : ℝ → ℝ}

/-- The same middle rectangle now uses the established lower bound,
whether or not it contains strictly fewer points. -/
theorem strong_deficit (hK : 0 < K)
    (hstep : ∀ {Q : Finset Pt} {b : ℝ}, InSquare Q → disp Q ≤ b →
      gamma - K * Real.sqrt b ≤ (Q.card:ℝ)*b)
    (hP : Generic P) (ha : disp P ≤ a) (hs : 0 < s) :
    a * ((P.card:ℝ) - ∑ e ∈ edges P, T P e s / s) ≤
      ((P.card:ℝ)*a - gamma) + K * Real.sqrt a + 2*gamma*s + a/s := by
  have hap := (disp_pos P).trans_le ha
  rcases lt_or_ge s (1/2) with hs' | hs'
  · have ht : 0 < 1-2*s := by linarith
    let Q := (middleRows P s).image (stretch s)
    have hle : Q.card ≤ (middleRows P s).card := Finset.card_image_le
    have h := hstep (stretch_generic hP hs').inSquare (stretch_bound ha hs hs')
    have hq : gamma * (1-2*s) - K*Real.sqrt a ≤ ((middleRows P s).card:ℝ)*a := by
      calc
        _ ≤ (gamma - K*Real.sqrt (a/(1-2*s))) * (1-2*s) := by
          rw [sub_mul, mul_assoc K]
          exact sub_le_sub_left (mul_le_mul_of_nonneg_left
            (stretch_error hap hs hs') hK.le) _
        _ ≤ (Q.card:ℝ)*(a/(1-2*s))*(1-2*s) := mul_le_mul_of_nonneg_right h ht.le
        _ ≤ _ := by
          rw [mul_assoc, div_mul_cancel₀ _ ht.ne']
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hap.le
    have hgap : ((middleRows P s).card:ℝ) - (∑ e ∈ edges P, T P e s / s) ≤ 1 / s := by
      rw [← Finset.sum_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hs]
      linarith only [sum_T_lower hP hs (by linarith),hs]
    have hmul := mul_le_mul_of_nonneg_left hgap hap.le
    rw [← mul_div_assoc, mul_one] at hmul
    linarith only [hq,hmul]
  · have hsum : 0 ≤ ∑ e ∈ edges P, T P e s / s :=
      Finset.sum_nonneg fun _ _ => div_nonneg (le_max_left _ _) hs.le
    linarith only [mul_nonneg hap.le hsum, div_pos hap hs,
      mul_nonneg hK.le (Real.sqrt_nonneg a),mul_le_mul_of_nonneg_left hs' gamma_pos.le]

/-- A common nonnegative majorant for the boundary loss at all scales. -/
def localLoss (f A : ℝ → ℝ) (t : ℝ) : ℝ := |A t| + signedLoss f A t

private theorem local_weight {r : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hτ : 0 < τ)
    (hf₀ : ∀ t, 0 ≤ f t) (t : ℝ) :
    (τ * Real.exp t + 2 * (a / (τ * Real.exp t))) * f t +
      (r + 2*gamma*(τ * Real.exp t) + a/(τ * Real.exp t)) * |A t| ≤
      (r + τ + a/τ) * localLoss f A t := by
  have he : a/(τ * Real.exp t) = a/τ * Real.exp (-t) := by
    rw [Real.exp_neg]
    field_simp
  have hp := div_pos ha hτ
  have hf := hf₀ t
  have hg := gamma_pos
  have h₁ := mul_le_mul_of_nonneg_right (show r ≤ r+τ+a/τ by linarith) (abs_nonneg (A t))
  have h₂ := mul_le_mul_of_nonneg_right (show τ ≤ r+τ+a/τ by linarith)
    (show 0 ≤ Real.exp t * f t + 2*gamma*(Real.exp t * |A t|) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (show a/τ ≤ r+τ+a/τ by linarith)
    (show 0 ≤ 2*(Real.exp (-t) * f t) + Real.exp (-t)*|A t| by positivity)
  rw [he, localLoss, signedLoss]
  linarith only [h₁,h₂,h₃]

theorem local_point {r : ℝ} (hr : 0 ≤ r)
    (hP : Generic P) (ha : disp P ≤ a) (hτ : 0 < τ)
    (hD : ∀ s : ℝ, 0 < s → a * ((P.card:ℝ) - ∑ e ∈ edges P, T P e s / s) ≤
      r + 2*gamma*s + a/s)
    (hf₀ : ∀ t, 0 ≤ f t) (hB₀ : ∀ t, 0 ≤ B t) (t : ℝ) :
    f t - (r + τ + a/τ) * localLoss f A t - a * P.card * (A t + 3 * B t) ≤
      a * ∑ e ∈ edges P, payoff P a τ f A B e t := by
  have hap := (disp_pos P).trans_le ha
  have hs := mul_pos hτ (Real.exp_pos t)
  have hmain := mul_le_mul_of_nonneg_right (sum_wT_all hP ha hs) (hf₀ t)
  have hd := hD _ hs
  rw [← Finset.sum_div] at hd
  have ht := (div_le_iff₀ hs).mpr (sum_T_le hP hs)
  have hp := mul_nonneg hap.le (sub_nonneg.mpr ht)
  have hA := (mul_le_mul_of_nonneg_left (neg_le_abs (A t)) hp).trans
    (mul_le_mul_of_nonneg_right hd (abs_nonneg (A t)))
  have hb' : ((active P (τ * Real.exp t)).card : ℝ) ≤ 3 * P.card := by
    exact_mod_cast card_active_le hP hs
  have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (hB₀ t)) hap.le
  rw [payoff_sum hP hap hτ]
  linarith only [hmain,hA,hB,local_weight (A := A) hr hap hτ hf₀ t]

end Golden.Sweep
end
end PartEnvelopeStrongPoint

/- Golden.EnvelopeStrong -/
section PartEnvelopeStrong
noncomputable section
open MeasureTheory
namespace Golden.Sweep

variable {K I a τ : ℝ} {P : Finset Pt} {f A B : ℝ → ℝ}

private theorem local_integral {r : ℝ} (hr : 0 ≤ r)
    (hP : Generic P) (ha : disp P ≤ a) (hτ : 0 < τ)
    (hD : ∀ s : ℝ, 0 < s → a * ((P.card:ℝ) - ∑ e ∈ edges P, T P e s / s) ≤
      r + 2*gamma*s + a/s)
    (hf : Integrable f) (hA : Integrable A) (hB : Integrable B)
    (hf₀ : ∀ t, 0 ≤ f t) (hB₀ : ∀ t, 0 ≤ B t)
    (hloss : Integrable (localLoss f A)) :
    (∫ t, f t) - (r + τ + a/τ) * (∫ t, localLoss f A t) -
      a * P.card * ((∫ t, A t) + 3 * (∫ t, B t)) ≤
      a * ∑ e ∈ edges P, cost P a τ f A B e := by
  have hi : ∀ e ∈ edges P, Integrable (payoff P a τ f A B e) :=
    fun _ _ => payoff_integrable hτ hf hA hB
  have h₁ : Integrable (fun t => f t - (r + τ + a/τ) * localLoss f A t) :=
    hf.sub (hloss.const_mul _)
  have h₂ : Integrable (fun t => a * P.card * (A t + 3 * B t)) :=
    (hA.add (hB.const_mul 3)).const_mul (a * P.card)
  have h₃ := (integrable_finsetSum _ hi).const_mul a
  calc
    _ = ∫ t, f t - (r + τ + a/τ) * localLoss f A t - a * P.card * (A t + 3 * B t) := by
      rw [integral_sub h₁ h₂, integral_sub hf (hloss.const_mul _), integral_const_mul,
        integral_const_mul, integral_add hA (hB.const_mul 3), integral_const_mul]
    _ ≤ ∫ t, a * ∑ e ∈ edges P, payoff P a τ f A B e t :=
      integral_mono (h₁.sub h₂) h₃ (local_point hr hP ha hτ hD hf₀ hB₀)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ hi]
      exact congrArg (fun x => a * x) (Finset.sum_congr rfl fun _ he =>
        payoff_integral hP he hτ)

/-- After proving the global estimate, the same weights control the
signed sum of pair deficits uniformly at every positive scale. -/
theorem strong_budget (hK : 0 < K)
    (hstep : ∀ {Q : Finset Pt} {b : ℝ}, InSquare Q → disp Q ≤ b →
      gamma - K * Real.sqrt b ≤ (Q.card:ℝ)*b)
    (hI : 0 < I)
    (hf : Integrable f) (hA : Integrable A) (hB : Integrable B)
    (hf₀ : ∀ t, 0 ≤ f t) (hB₀ : ∀ t, 0 ≤ B t)
    (hfm : (∫ t, f t) = I) (hAm : (∫ t, A t) = alpha*I) (hBm : (∫ t, B t) = beta*I)
    (hfp : Integrable (fun t => Real.exp t * f t))
    (hfn : Integrable (fun t => Real.exp (-t) * f t))
    (hAp : Integrable (fun t => Real.exp t * |A t|))
    (hAn : Integrable (fun t => Real.exp (-t) * |A t|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Finset Pt} {a τ : ℝ}, Generic P → disp P ≤ a → 0 < τ →
      a * (∑ e ∈ edges P, -cost P a τ f A B e) ≤
        C * (((P.card:ℝ)*a - gamma) + K * Real.sqrt a + τ + a/τ) := by
  have hloss : Integrable (localLoss f A) :=
    hA.abs.add (((hfp.add (hfn.const_mul 2)).add (hAp.const_mul (2*gamma))).add hAn)
  let M := ∫ t, localLoss f A t
  let J := alpha*I + 3*(beta*I)
  have hJ : J * gamma = I := by
    unfold J
    linarith only [congrArg (fun x : ℝ => x * I) mass_eq]
  have Jp : 0 < J := pos_of_mul_pos_left (hJ.symm ▸ hI) gamma_pos.le
  refine ⟨J + |M|, by positivity, ?_⟩
  intro P a τ hP ha hτ
  have hap := (disp_pos P).trans_le ha
  let r := (P.card:ℝ)*a - gamma + K * Real.sqrt a
  have hr : 0 ≤ r := by
    unfold r
    linarith only [hstep hP.inSquare ha]
  have hD : ∀ s : ℝ, 0 < s →
      a * ((P.card:ℝ) - ∑ e ∈ edges P, T P e s / s) ≤ r + 2*gamma*s + a/s :=
    fun _ hs => strong_deficit hK hstep hP ha hs
  have h := local_integral hr hP ha hτ hD hf hA hB hf₀ hB₀ hloss
  rw [hfm,hAm,hBm] at h
  have h₁ : (P.card:ℝ)*a - gamma ≤ r + τ + a/τ := by
    unfold r
    linarith only [mul_nonneg hK.le (Real.sqrt_nonneg a), hτ, div_pos hap hτ]
  have h₂ := mul_le_mul_of_nonneg_left h₁ Jp.le
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self M)
    (show 0 ≤ r + τ + a/τ by positivity)
  change I - (r + τ + a/τ) * M - a * P.card * J ≤ _ at h
  change _ ≤ (J + |M|) * (r + τ + a/τ)
  rw [Finset.sum_neg_distrib]
  linarith only [h,h₂,h₃,hJ]

end Golden.Sweep
end
end PartEnvelopeStrong

/- Golden.SharpBudget -/
section PartSharpBudget
noncomputable section
open Real
namespace Golden.Fast

def loss (a τ : ℝ) (P : Finset Pt) (e : Sweep.Edge) : ℝ :=
    -Sweep.cost P a τ f A B e

theorem loss_nonneg {P : Finset Pt} {a τ : ℝ} {e : Sweep.Edge}
    (hP : Generic P) (ha : disp P ≤ a) (ht : 0 < τ) (he : e ∈ Sweep.edges P) :
    0 ≤ loss a τ P e :=
  neg_nonneg.mpr (nonpos hP ha ht e he)

theorem global_budget :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {P : Finset Pt} {a τ : ℝ},
      Generic P → disp P ≤ a → 0 < τ →
      a * (∑ e ∈ Sweep.edges P, loss a τ P e) ≤
        C * (((P.card:ℝ)*a - gamma) + K * √a + τ + a/τ) := by
  obtain ⟨K,hK,h⟩ := step
  obtain ⟨M,hM,hm⟩ := decay
  obtain ⟨hfp,hfn,hAp,hAn⟩ := fast_decay hM hm
  have hK' : 0 < K := by linarith
  have hs : ∀ {P : Finset Pt} {a : ℝ}, InSquare P → disp P ≤ a →
      gamma-K*√a ≤ (P.card:ℝ)*a := fun hP ha => Sweep.critical_square hK h hP ha
  obtain ⟨C,hC,hb⟩ := Sweep.strong_budget hK' (@hs) zero_lt_one integrable_f
    integrable_A integrable_B (fun t => (f_pos t).le) (fun t => (B_pos t).le)
    integral_f (by rw [integral_A,mul_one]) (by rw [integral_B,mul_one]) hfp hfn hAp hAn
  exact ⟨K,C,hK',hC,fun hP ha ht => hb hP ha ht⟩

private theorem error_bound {a s K C b : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hK : 0 < K) (hC : 0 < C) (hb : 0 < b)
    (hn : 4*C*(2*K+4)/b < s) (hg : |s^2*a-gamma| < min (1/2) (b/(4*C))) :
    C * (s^2*a-gamma + K*√a + 1/s + a/(1/s)) ≤ a * (b*s^2) := by
  have h₁ := abs_lt.mp (hg.trans_le (min_le_left _ _))
  have h₂ := (abs_lt.mp (hg.trans_le (min_le_right _ _))).2
  have h₃ : 1/2 < s^2*a := by linarith [gamma_bounds.1, h₁.1]
  have h₄ : s^2*a ≤ 3 := by linarith [gamma_bounds.2, h₁.2]
  have hroot : s * √a ≤ 2 := by
    have hsq : (s * √a)^2 ≤ 3 := by rw [mul_pow, sq_sqrt ha.le]; exact h₄
    nlinarith only [hsq]
  have hu : K*√a + 1/s + a/(1/s) ≤ (2*K+4)/s := by
    rw [one_div, div_inv_eq_mul, ← one_div, le_div_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
    linarith only [mul_le_mul_of_nonneg_left hroot hK.le, h₄]
  rw [div_lt_iff₀ hb] at hn
  rw [lt_div_iff₀ (by positivity : 0 < 4*C)] at h₂
  have hm : C*((2*K+4)/s) < b/4 := by
    rw [← mul_div_assoc, div_lt_iff₀ hs]
    linarith only [hn]
  linarith only [mul_le_mul_of_nonneg_left hu hC.le, h₂, hm,
    mul_lt_mul_of_pos_right h₃ hb]

theorem uniform_totals (b M : ℝ) (hb : 0 < b) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → M < √n ∧
      ∀ P : Finset Pt, ∀ a : ℝ, Generic P → P.card = n → disp P ≤ a →
        |(n:ℝ)*a - gamma| < c →
        (∑ e ∈ Sweep.edges P, loss a (1 / √n) P e) ≤ b*(n:ℝ) := by
  obtain ⟨K,C,hK,hC,h⟩ := global_budget
  let R := 4*C*(2*K+4)/b
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max (M^2) (R^2))
  refine ⟨min (1/2) (b/(4*C)), lt_min (by norm_num) (by positivity), N, ?_⟩
  intro n hn
  have hu := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hs := (lt_sqrt hM.le).mpr hu.1
  refine ⟨hs,?_⟩
  intro P a hP hc ha hg
  have ha' := (disp_pos P).trans_le ha
  have hq := (lt_sqrt hR.le).mpr hu.2
  have he := error_bound ha' (hM.trans hs) hK hC hb hq
    (by rwa [sq_sqrt (Nat.cast_nonneg n)])
  rw [sq_sqrt (Nat.cast_nonneg n), ← hc] at he
  rw [← hc]
  exact le_of_mul_le_mul_left ((h hP ha (one_div_pos.mpr (hc ▸ (hM.trans hs) : 0 < √P.card))).trans he) ha'

end Golden.Fast
end
end PartSharpBudget

/- Golden.CoerciveCriticalProduct -/
section PartCoerciveCriticalProduct
noncomputable section
namespace Golden.Fast

/-- Coordinate-product stability from independent overlap and area bounds. -/
theorem product_control (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ X r u : ℝ, |X-gamma| < b → 0 < r → r ≤ 1 →
      0 ≤ u → u ≤ 1 → |r-rho| < b → 1-u < b → |X*u*r - 1/Real.sqrt 5| < ε := by
  let z := ε/8
  have hz : 0 < z := by unfold z; positivity
  refine ⟨z,hz,?_⟩
  intro X r u hX hr hr1 hu hu1 hrz huz
  have hur : |u*r-rho| < 2*z := by
    obtain ⟨hl, ht⟩ := abs_lt.mp hrz
    have h1 := mul_nonneg (sub_nonneg.mpr hu1) hr.le
    have h2 := mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hr1)
    rw [abs_lt]
    constructor <;> linarith
  have hxr : |(X-gamma)*(u*r)| < z := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hu hr.le)]
    have hur1 : u*r ≤ 1 := (mul_le_of_le_one_right hu hr1).trans hu1
    exact (mul_le_of_le_one_right (abs_nonneg _) hur1).trans_lt hX
  have hgr : |gamma*(u*r-rho)| < 4*z := by
    rw [abs_mul, abs_of_pos gamma_pos]
    have hle := mul_lt_mul_of_pos_left hur gamma_pos
    linarith [mul_lt_mul_of_pos_right gamma_bounds.2 hz]
  rw [← gamma_rho, show X*u*r - gamma*rho = (X-gamma)*(u*r) + gamma*(u*r-rho) by ring]
  apply (abs_add_le _ _).trans_lt
  unfold z at hxr hgr
  linarith

end Golden.Fast
end
end PartCoerciveCriticalProduct

/- Golden.CoerciveProduct -/
section PartCoerciveProduct
noncomputable section
namespace Golden

/-- A uniform lower bound on the duration converts small total defect
into concentration of the actual coordinate product. -/
theorem product_control (ε b : ℝ) (he : 0 < ε) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X r u G : ℝ, |X-gamma| < c → 0 < r → r ≤ 1 →
      0 ≤ u → u ≤ 1 → b ≤ G →
      (1/1000000)*G*((r-rho)^2+1-u) < c → |X*u*r - 1/Real.sqrt 5| < ε := by
  let z := ε/8
  let h := min z (z^2)
  have hz : 0 < z := by unfold z; positivity
  have hh : 0 < h := lt_min hz (sq_pos_of_pos hz)
  let c := min z ((1/1000000)*b*h)
  refine ⟨c, lt_min hz (by positivity), ?_⟩
  intro X r u G hX hr hr1 hu hu1 hG hloss
  have hsmall : (r-rho)^2+1-u < h := by
    by_contra! hbad
    have hle : (1/1000000)*b*h ≤ (1/1000000)*G*((r-rho)^2+1-u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num)) hbad hh.le
        (mul_nonneg (by norm_num) (hb.le.trans hG))
    exact (not_lt_of_ge (le_trans (min_le_right _ _) hle)) hloss
  have hsq : (r-rho)^2 < z^2 := by linarith [hsmall.trans_le (min_le_right _ _)]
  have hrz : |r-rho| < z := by
    rw [abs_lt]
    constructor <;> nlinarith only [hz, hsq]
  have huz : 1-u < z := by linarith [hsmall.trans_le (min_le_left _ _), sq_nonneg (r-rho)]
  have hur : |u*r-rho| < 2*z := by
    obtain ⟨hl, ht⟩ := abs_lt.mp hrz
    have h1 := mul_nonneg (sub_nonneg.mpr hu1) hr.le
    have h2 := mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hr1)
    rw [abs_lt]
    constructor <;> linarith
  have hxr : |(X-gamma)*(u*r)| < z := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hu hr.le)]
    have hur1 : u*r ≤ 1 := (mul_le_of_le_one_right hu hr1).trans hu1
    exact (mul_le_of_le_one_right (abs_nonneg _) hur1).trans_lt
      (hX.trans_le (min_le_left _ _))
  have hgr : |gamma*(u*r-rho)| < 4*z := by
    rw [abs_mul, abs_of_pos gamma_pos]
    have hle := mul_lt_mul_of_pos_left hur gamma_pos
    linarith [mul_lt_mul_of_pos_right gamma_bounds.2 hz]
  rw [← gamma_rho, show X*u*r - gamma*rho = (X-gamma)*(u*r) + gamma*(u*r-rho) by ring]
  apply (abs_add_le _ _).trans_lt
  unfold z at hxr hgr
  linarith

/-- One bounded coordinate gap forces the transverse gap away from zero
when the rescaled product is close to the golden product. -/
theorem gap_control {K w v s : ℝ} (hk : 0 < K) (hw : 0 < w) (hs : 0 < s)
    (hv : v*s ≤ K) (hm : |s^2*w*v - 1/Real.sqrt 5| < 1/10) :
    1/(10*K) ≤ w*s := by
  have hp : (1:ℝ)/3 < 1/Real.sqrt 5 := by
    rw [lt_div_iff₀ root5_pos]
    linarith [root5_bounds.2]
  have hlo := (abs_lt.mp hm).1
  have hle := mul_le_mul_of_nonneg_left hv (mul_pos hw hs).le
  rw [div_le_iff₀ (show 0 < 10*K by positivity)]
  nlinarith only [hp, hlo, hle]

end Golden
end
end PartCoerciveProduct

/- Golden.SweepLocal -/
section PartSweepLocal
noncomputable section
open scoped Classical
namespace Golden.Sweep

variable {P : Finset Pt} {p q z : Pt} {R τ s : ℝ}

def zoom (s : ℝ) (z p : Pt) : Pt := (s * (p.1 - z.1), s * (p.2 - z.2))

def transpose (P : Finset Pt) : Finset Pt := P.image Prod.swap

def LocalInterior (z : Pt) (R τ : ℝ) : Prop :=
  (R + 1) * τ < z.1 ∧ z.1 + (R + 1) * τ < 1 ∧
  (R + 1) * τ < z.2 ∧ z.2 + (R + 1) * τ < 1

theorem LocalInterior.swap (hz : LocalInterior z R τ) : LocalInterior z.swap R τ :=
  ⟨hz.2.2.1,hz.2.2.2,hz.1,hz.2.1⟩

theorem zoom_injective (hs : 0 < s) (z : Pt) : Function.Injective (zoom s z) := by
  intro p q h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only [zoom] at hx hy
  exact Prod.ext (sub_left_inj.mp (mul_left_cancel₀ hs.ne' hx))
    (sub_left_inj.mp (mul_left_cancel₀ hs.ne' hy))

theorem dist_swap (p z : Pt) : distMax p.swap z.swap = distMax p z := max_comm _ _

theorem mem_transpose : p.swap ∈ transpose P ↔ p ∈ P := by
  unfold transpose
  constructor
  · intro h
    obtain ⟨q,hq,h⟩ := Finset.mem_image.mp h
    exact Prod.swap_injective h ▸ hq
  · exact Finset.mem_image_of_mem _

theorem transpose_transpose (P : Finset Pt) : transpose (transpose P) = P := by
  ext p
  rw [← mem_transpose (p := p) (P := P), ← mem_transpose (p := p.swap)]
  simp only [Prod.swap_swap]

theorem transpose_card (P : Finset Pt) : (transpose P).card = P.card :=
  Finset.card_image_of_injOn Prod.swap_injective.injOn

theorem transpose_generic (hP : Generic P) : Generic (transpose P) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨a,b,c,d⟩ := hP.1 p hp
    exact ⟨c,d,a,b⟩
  · intro p hp q hq h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact congrArg Prod.swap (hP.2.2 _ ha _ hb h)
  · intro p hp q hq h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact congrArg Prod.swap (hP.2.1 _ ha _ hb h)

theorem transpose_areas (P : Finset Pt) : areas P ⊆ areas (transpose P) := by
  rintro x ⟨l,r,b,t,a₁,a₂,a₃,a₄,a₅,a₆,hv,rfl⟩
  refine ⟨b,t,l,r,a₄,a₅,a₆,a₁,a₂,a₃,?_,mul_comm _ _⟩
  intro p hp h₁ h₂ h₃ h₄
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  exact hv q hq h₃ h₄ h₁ h₂

theorem transpose_disp (P : Finset Pt) : disp (transpose P) = disp P := by
  have h := transpose_areas (transpose P)
  rw [transpose_transpose] at h
  exact congrArg sSup (Set.Subset.antisymm h (transpose_areas P))

/-- Take the first horizontal neighbour of p in a strip containing q. -/
theorem first_neighbour {η : ℝ} (hp : p ∈ strip P η s) (hq : q ∈ strip P η s)
    (hx : p.1 < q.1) :
    ∃ b : Pt, Adj (strip P η s) (p,b) ∧ b.1 ≤ q.1 := by
  let S := (strip P η s).filter fun z => p.1 < z.1
  have h : q ∈ S := Finset.mem_filter.mpr ⟨hq,hx⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S Prod.fst ⟨q,h⟩
  obtain ⟨hb,hx'⟩ := Finset.mem_filter.mp hb
  refine ⟨b,⟨hp,hb,hx',?_⟩,hmin q h⟩
  intro a ha hgap
  exact hgap.2.not_ge (hmin a (Finset.mem_filter.mpr ⟨ha,hgap.1⟩))

theorem v_abs (e : Edge) : v e = |e.2.2 - e.1.2| := by
  unfold v hi lo
  rcases le_total e.1.2 e.2.2 with h | h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring

/-- One extra strip unit on either side ensures at least one full unit
of total slack, without any a priori lower bound on point separation. -/
theorem local_gap (hP : Generic P) (_hR : 0 ≤ R) (hτ : 0 < τ)
    (hz : LocalInterior z R τ) (hp : p ∈ P) (hq : q ∈ P)
    (hpz : distMax p z ≤ R * τ) (hqz : distMax q z ≤ R * τ) (hx : p.1 < q.1) :
    ∃ e ∈ edges P, e.1 = p ∧ e.2.1 ≤ q.1 ∧ distMax e.2 z ≤ (R + 1) * τ ∧
      w e / τ ≤ (q.1 - p.1) / τ ∧ v e / τ ≤ 2 * R + 1 ∧
      2 * R + 2 < H P e / τ ∧ 1 < (D P e + U P e) / τ := by
  let η := z.2 - (R + 1) * τ
  let s := (2 * R + 2) * τ
  have hyl : η + s = z.2 + (R + 1) * τ := by unfold η s; ring
  have hη : 0 ≤ η := sub_nonneg.mpr hz.2.2.1.le
  have hη' : η < 1 - s := lt_sub_iff_add_lt.mpr (hyl.trans_lt hz.2.2.2)
  obtain ⟨hpx,hpy⟩ := max_le_iff.mp hpz
  obtain ⟨hqx,hqy⟩ := max_le_iff.mp hqz
  obtain ⟨hpx₁,hpx₂⟩ := abs_le.mp hpx
  obtain ⟨hpy₁,hpy₂⟩ := abs_le.mp hpy
  obtain ⟨hqx₁,hqx₂⟩ := abs_le.mp hqx
  obtain ⟨hqy₁,hqy₂⟩ := abs_le.mp hqy
  have hp' : p ∈ strip P η s :=
    mem_strip.mpr ⟨hp, by unfold η; linarith, by linarith⟩
  have hq' : q ∈ strip P η s :=
    mem_strip.mpr ⟨hq, by unfold η; linarith, by linarith⟩
  obtain ⟨b,hb,hbq⟩ := first_neighbour hp' hq' hx
  obtain ⟨he,hl,hr⟩ := interval_of_adj hη hη' hb
  have hbp : p.1 < b.1 := hb.2.2.1
  have hby : |b.2 - z.2| ≤ (R + 1) * τ := by
    obtain ⟨_,h₁,h₂⟩ := mem_strip.mp hb.2.1
    change η < b.2 at h₁
    change b.2 ≤ η + s at h₂
    unfold η at h₁
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hheight : (2 * R + 2) * τ < H P (p,b) := by
    have h₁ := (max_le_iff.mp hl).1
    have h₂ := (lt_min_iff.mp hr).2
    change s < top P (p,b) - bot P (p,b)
    linarith only [h₁,h₂]
  have hv : v (p,b) ≤ (2 * R + 1) * τ := by
    rw [v_abs]
    change |b.2 - p.2| ≤ _
    apply (abs_sub_le b.2 z.2 p.2).trans
    rw [abs_sub_comm z.2 p.2]
    linarith only [hby,hpy]
  refine ⟨(p,b),he,rfl,hbq,max_le ?_ hby,div_le_div_of_nonneg_right ?_ hτ.le,
    (div_le_iff₀ hτ).mpr hv,(lt_div_iff₀ hτ).mpr hheight,(lt_div_iff₀ hτ).mpr ?_⟩
  · change |b.1 - z.1| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact sub_le_sub_right hbq p.1
  · have hsplit := (edge_bounds hP he).2.2.2.2.1
    linarith only [hsplit,hheight,hv]

end Golden.Sweep
end
end PartSweepLocal

/- Golden.SweepLocalSep -/
section PartSweepLocalSep
noncomputable section
namespace Golden.Sweep

variable {P : Finset Pt} {p q z : Pt} {R τ d : ℝ} {e : Edge}

def SepXY (P : Finset Pt) (z : Pt) (R τ d : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → distMax p z ≤ R * τ → distMax q z ≤ R * τ →
    d * τ ≤ |q.1 - p.1| ∧ d * τ ≤ |q.2 - p.2|

def GapLower (P : Finset Pt) (z : Pt) (R τ d : ℝ) : Prop :=
  ∀ e ∈ edges P, distMax e.1 z ≤ R * τ → distMax e.2 z ≤ (R + 1) * τ →
    v e / τ ≤ 2 * R + 1 → 2 * R + 2 < H P e / τ → d ≤ w e / τ

theorem GapLower.bound (hgap : GapLower P z R τ d) (hP : Generic P)
    (hR : 0 ≤ R) (hτ : 0 < τ) (hz : LocalInterior z R τ)
    (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q)
    (hpz : distMax p z ≤ R * τ) (hqz : distMax q z ≤ R * τ) :
    d * τ ≤ |q.1 - p.1| := by
  have diff : p.1 ≠ q.1 := fun h => hne (hP.2.1 _ hp _ hq h)
  rcases lt_or_gt_of_ne diff with h | h
  · obtain ⟨e,he,he₁,_,he₂,hw,hv,hH,_⟩ := local_gap hP hR hτ hz hp hq hpz hqz h
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact (le_div_iff₀ hτ).mp ((hgap _ he (he₁.symm ▸ hpz) he₂ hv hH).trans hw)
  · obtain ⟨e,he,he₁,_,he₂,hw,hv,hH,_⟩ := local_gap hP hR hτ hz hq hp hqz hpz h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact (le_div_iff₀ hτ).mp ((hgap _ he (he₁.symm ▸ hqz) he₂ hv hH).trans hw)

theorem sep_of_gaps (hP : Generic P) (hR : 0 ≤ R) (hτ : 0 < τ)
    (hz : LocalInterior z R τ) (hx : GapLower P z R τ d)
    (hy : GapLower (transpose P) z.swap R τ d) : SepXY P z R τ d := by
  intro a ha b hb hne haz hbz
  exact ⟨hx.bound hP hR hτ hz ha hb hne haz hbz,
    hy.bound (transpose_generic hP) hR hτ hz.swap
      (mem_transpose.mpr ha) (mem_transpose.mpr hb)
      (fun h => hne (Prod.swap_injective h))
      (by rwa [dist_swap]) (by rwa [dist_swap])⟩

theorem LocalInterior.mono {S : ℝ} (hz : LocalInterior z S τ) (hτ : 0 < τ)
    (h : R ≤ S) : LocalInterior z R τ := by
  have he := mul_le_mul_of_nonneg_right (add_le_add_left h 1) hτ.le
  obtain ⟨a,b,c,d⟩ := hz
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem SepXY.mono {S : ℝ} (hsep : SepXY P z S τ d) (hτ : 0 < τ)
    (h : R ≤ S) : SepXY P z R τ d := by
  intro a ha b hb hne haz hbz
  have he := mul_le_mul_of_nonneg_right h hτ.le
  exact hsep a ha b hb hne (haz.trans he) (hbz.trans he)

/-- In an interior window a short lower margin would supply a point
in the larger window violating the vertical separation there. -/
theorem D_of_sep (hτ : 0 < τ) (hz : LocalInterior z R τ)
    (hd : d ≤ 1) (hsep : SepXY P z (R + 1) τ d) (he : e ∈ edges P)
    (hp : distMax e.1 z ≤ R * τ) (hq : distMax e.2 z ≤ R * τ) :
    d * τ ≤ D P e := by
  have hle : R * τ ≤ (R + 1) * τ := by linarith
  have hdτ : d * τ ≤ τ := mul_le_of_le_one_left hτ.le hd
  obtain ⟨ha,hb,_,_⟩ := mem_edges.mp he
  obtain ⟨hx₁,hy₁⟩ := max_le_iff.mp hp
  obtain ⟨hx₂,hy₂⟩ := max_le_iff.mp hq
  obtain ⟨hl₁,hu₁⟩ := abs_le.mp hy₁
  obtain ⟨hl₂,hu₂⟩ := abs_le.mp hy₂
  have hlo : z.2 - R * τ ≤ lo e := le_min (by linarith) (by linarith)
  have hhi : lo e ≤ z.2 + R * τ := (min_le_left _ _).trans (by linarith)
  unfold D
  by_contra! h
  rcases bot_spec P e with h₀ | ⟨b,hbP,hbx,hby,hb₀⟩
  · linarith [hz.2.2.1]
  have hzb : distMax b z ≤ (R + 1) * τ := by
    apply max_le
    · have hl := (abs_le.mp hx₁).1
      have hu := (abs_le.mp hx₂).2
      exact abs_le.mpr ⟨by linarith [hbx.1],by linarith [hbx.2]⟩
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hsepY : d * τ ≤ lo e - b.2 := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hby.le)]
    rcases le_total e.1.2 e.2.2 with hl | hl
    · rw [lo, min_eq_left hl]
      exact (hsep b hbP e.1 ha (fun k => hbx.1.ne (congrArg Prod.fst k.symm))
        hzb (hp.trans hle)).2
    · rw [lo, min_eq_right hl]
      exact (hsep b hbP e.2 hb (fun k => hbx.2.ne (congrArg Prod.fst k))
        hzb (hq.trans hle)).2
  linarith

theorem slack_of_sep (hP : Generic P) (hR : 0 ≤ R) (hτ : 0 < τ)
    (hz : LocalInterior z R τ) (hd : d ≤ 1) (hsep : SepXY P z (3 * R + 10) τ d)
    (he : e ∈ edges P) (hp : distMax e.1 z ≤ R * τ) (hq : distMax e.2 z ≤ R * τ) :
    d * τ ≤ D P e + U P e :=
  (D_of_sep hτ hz hd (hsep.mono hτ (by linarith)) he hp hq).trans
    (le_add_of_nonneg_right (edge_bounds hP he).2.2.2.1.le)

end Golden.Sweep
end
end PartSweepLocalSep

/- Golden.RigidStatement -/
section PartRigidStatement
/-!
Rigidity of a planar support. Boxes in the visibility test are closed,
including degenerate segments. The area bound tests *open* boxes.
-/
noncomputable section
namespace Golden.Rigid

def side (a b x : ℝ) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

def localOn (P : Set Pt) (X Y : Pt → ℝ) : Prop :=
  ∀ l r b t : ℝ, ∃ Q : Finset Pt,
    ∀ z ∈ P, l ≤ X z → X z ≤ r → b ≤ Y z → Y z ≤ t → z ∈ Q

def holesOn (P : Set Pt) (X Y : Pt → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ l r b t : ℝ, l < r → b < t → A < (r - l) * (t - b) →
    ∃ z ∈ P, l < X z ∧ X z < r ∧ b < Y z ∧ Y z < t

def visOn (P : Set Pt) (X Y : Pt → ℝ) (p q : Pt) : Prop :=
  p ∈ P ∧ q ∈ P ∧ p ≠ q ∧
    ∀ z ∈ P, side (X p) (X q) (X z) → side (Y p) (Y q) (Y z) → z = p ∨ z = q

def LocalFinite (P : Set Pt) := localOn P Prod.fst Prod.snd
def BoundedHoles (P : Set Pt) := holesOn P Prod.fst Prod.snd
def Visible (P : Set Pt) (p q : Pt) := visOn P Prod.fst Prod.snd p q

def VisibleEquality (P : Set Pt) : Prop :=
  ∀ p q : Pt, Visible P p q → |(q.1 - p.1) * (q.2 - p.2)| = 1 / Real.sqrt 5

def Claim : Prop :=
  ∀ P : Set Pt, LocalFinite P → BoundedHoles P → VisibleEquality P →
    ∃ u : Pt, ∃ s : ℝ, 0 < s ∧ P = Set.range (goldenPoint u s)

end Golden.Rigid
end
end PartRigidStatement

/- Golden.RigidAlgebra -/
section PartRigidAlgebra
noncomputable section
namespace Golden.Rigid

lemma root_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

lemma root_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma phi_gt : 1 < phi := by
  have h : 1 < Real.sqrt 5 := by nlinarith [root_pos, root_sq]
  unfold phi
  linarith

lemma phi_mult : phi * phi = phi + 1 := by
  unfold phi
  nlinarith [root_sq]

lemma c_pos : 0 < 1 / Real.sqrt 5 := one_div_pos.2 root_pos

/-- Two visible products at the closest blocker. The scales can be arbitrary. -/
lemma blocker_algebra {w v u d : ℝ} (hw : 0 < w) (hv : 0 < v) (hd : 0 < d)
    (h₁ : u * d = w * v) (h₂ : (w - u) * (v + d) = w * v) :
    u = (phi - 1) * w ∧ d = phi * v := by
  have h : w * (d ^ 2 - d * v - v ^ 2) = 0 := by
    linarith only [congrArg (fun a : ℝ => a * (v + d)) h₁,
      congrArg (fun a : ℝ => a * d) h₂]
  have h' := (mul_eq_zero.mp h).resolve_left hw.ne'
  have hfactor : (d - phi * v) * (d + (phi - 1) * v) = 0 := by
    linarith only [h', congrArg (fun a : ℝ => a * v ^ 2) phi_mult]
  have hplus : 0 < d + (phi - 1) * v :=
    add_pos hd (mul_pos (sub_pos.2 phi_gt) hv)
  have hd' := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hplus.ne')
  refine ⟨?_, hd'⟩
  apply mul_right_cancel₀ hd.ne'
  rw [h₁, hd']
  linarith only [congrArg (fun a : ℝ => a * w * v) phi_mult]

def move (p e : Pt) : Pt := (p.1 + e.1, p.2 + e.2)
def rev (e : Pt) : Pt := (-e.1, -e.2)
def M (e : Pt) : Pt := (phi * e.1, (1 - phi) * e.2)
def Minv (e : Pt) : Pt := ((phi - 1) * e.1, -phi * e.2)

lemma M_inv (e : Pt) : M (Minv e) = e := by
  apply Prod.ext
  · dsimp [M, Minv]
    linarith only [congrArg (fun a : ℝ => a * e.1) phi_mult]
  · dsimp [M, Minv]
    linarith only [congrArg (fun a : ℝ => a * e.2) phi_mult]

lemma inv_M (e : Pt) : Minv (M e) = e := by
  apply Prod.ext
  · dsimp [M, Minv]
    linarith only [congrArg (fun a : ℝ => a * e.1) phi_mult]
  · dsimp [M, Minv]
    linarith only [congrArg (fun a : ℝ => a * e.2) phi_mult]

@[simp] lemma rev_rev (e : Pt) : rev (rev e) = e := by
  simp [rev]

@[simp] lemma move_rev (p e : Pt) : move (move p e) (rev e) = p := by
  simp [move, rev]

@[simp] lemma rev_move (p e : Pt) : move (move p (rev e)) e = p := by
  simp [move, rev]

def cell (p e : Pt) (a b : ℝ) : Pt :=
  (p.1 + e.1 * (a + b * phi), p.2 + e.2 * (a + b * (1 - phi)))

lemma cell_incr₁ (p e : Pt) (a b : ℝ) :
    cell p e (a + 1) b = move (cell p e a b) e := by
  apply Prod.ext <;> dsimp [cell, move] <;> ring

lemma cell_decr₁ (p e : Pt) (a b : ℝ) :
    cell p e (a - 1) b = move (cell p e a b) (rev e) := by
  apply Prod.ext <;> dsimp [cell, move, rev] <;> ring

lemma cell_incr₂ (p e : Pt) (a b : ℝ) :
    cell p e a (b + 1) = move (cell p e a b) (M e) := by
  apply Prod.ext <;> dsimp [cell, move, M] <;> ring

lemma cell_decr₂ (p e : Pt) (a b : ℝ) :
    cell p e a (b - 1) = move (cell p e a b) (rev (M e)) := by
  apply Prod.ext <;> dsimp [cell, move, rev, M] <;> ring

lemma cell_span (p e z : Pt) (hx : 0 < e.1) (hy : 0 < e.2) :
    ∃ a b : ℝ, cell p e a b = z := by
  let X := (z.1 - p.1) / e.1
  let Y := (z.2 - p.2) / e.2
  let b := (X - Y) / (2 * phi - 1)
  have hb : b * (2 * phi - 1) = X - Y :=
    div_mul_cancel₀ _ (show 2 * phi - 1 ≠ 0 by linarith [phi_gt])
  have h₁ : X - b * phi + b * phi = X := by ring
  have h₂ : X - b * phi + b * (1 - phi) = Y := by linarith only [hb]
  refine ⟨X - b * phi, b, Prod.ext ?_ ?_⟩
  · dsimp only [cell]
    rw [h₁, show e.1 * X = z.1 - p.1 from mul_div_cancel₀ _ hx.ne']
    ring
  · dsimp only [cell]
    rw [h₂, show e.2 * Y = z.2 - p.2 from mul_div_cancel₀ _ hy.ne']
    ring

lemma cell_product (p e : Pt) (a b i j : ℝ) :
    ((cell p e a b).1 - (cell p e i j).1) *
     ((cell p e a b).2 - (cell p e i j).2) =
      (e.1 * e.2) * ((a-i)^2 + (a-i)*(b-j) - (b-j)^2) := by
  dsimp [cell]
  linarith only [congrArg (fun x : ℝ => x * e.1 * e.2 * (b-j)^2) phi_mult]

lemma round_int (a : ℝ) : ∃ i : ℤ, -(1/2 : ℝ) ≤ a - i ∧ a - i ≤ 1/2 := by
  refine ⟨⌊a + 1/2⌋, ?_, ?_⟩
  · linarith only [Int.floor_le (a + 1/2)]
  · linarith only [Int.lt_floor_add_one (a + 1/2)]

lemma cell_residual {a b : ℝ}
    (ha : -(1/2 : ℝ) ≤ a ∧ a ≤ 1/2) (hb : -(1/2 : ℝ) ≤ b ∧ b ≤ 1/2) :
    |a^2 + a*b - b^2| < 1 := by
  have ha' : a^2 ≤ 1/4 := by nlinarith [ha.1, ha.2]
  have hb' : b^2 ≤ 1/4 := by nlinarith [hb.1, hb.2]
  exact abs_lt.mpr ⟨by nlinarith [sq_nonneg (a+b)], by nlinarith [sq_nonneg (a-b)]⟩

end Golden.Rigid
end
end PartRigidAlgebra

/- Golden.RigidVisibility -/
section PartRigidVisibility
noncomputable section
open scoped Classical
namespace Golden.Rigid

lemma side_iff {a b x : ℝ} : side a b x ↔ min a b ≤ x ∧ x ≤ max a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨fun k => k.elim id (fun j => ⟨h.trans j.1, j.2.trans h⟩), Or.inl⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨fun k => k.elim (fun j => ⟨h.trans j.1, j.2.trans h⟩) id, Or.inr⟩

lemma side_endpoint (a b : ℝ) : side a b b :=
  side_iff.mpr ⟨min_le_right _ _, le_max_right _ _⟩

lemma side_trans {a b x y : ℝ} (hx : side a b x) (hy : side a x y) :
    side a b y := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact Or.inl ⟨hy.1, hy.2.trans hx.2⟩
  · exact Or.inl ⟨hx.1.trans hy.1, hy.2.trans (hx.1.trans hx.2)⟩
  · exact Or.inr ⟨(hx.1.trans hx.2).trans hy.1, hy.2.trans hx.2⟩
  · exact Or.inr ⟨hx.1.trans hy.1, hy.2⟩

lemma side_dist {a b x : ℝ} (hx : side a b x) :
    |x - a| ≤ |b - a| ∧ (|x - a| = |b - a| → x = b) := by
  rcases hx with hx|hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx.1),
      abs_of_nonneg (sub_nonneg.mpr (hx.1.trans hx.2))]
    exact ⟨sub_le_sub_right hx.2 _, fun h => by linarith only [h]⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr (hx.1.trans hx.2))]
    exact ⟨neg_le_neg (sub_le_sub_right hx.1 _), fun h => by linarith only [h]⟩

/-- In a nontrivial closed box, take the nearest point to one corner in
the one-norm. This also works when the box is a segment. -/
theorem descend {P : Set Pt} (h : LocalFinite P) {p q : Pt} (hp : p ∈ P) (hq : q ∈ P)
    (hpq : p ≠ q) :
    ∃ z : Pt, Visible P p z ∧ side p.1 q.1 z.1 ∧ side p.2 q.2 z.2 := by
  obtain ⟨Q,hQ⟩ := h (min p.1 q.1) (max p.1 q.1) (min p.2 q.2) (max p.2 q.2)
  let S := Q.filter fun z => z ∈ P ∧ p ≠ z ∧ side p.1 q.1 z.1 ∧ side p.2 q.2 z.2
  have mem (z : Pt) (hz : z ∈ P) (hn : p ≠ z)
      (hx : side p.1 q.1 z.1) (hy : side p.2 q.2 z.2) : z ∈ S :=
    Finset.mem_filter.mpr ⟨hQ z hz (side_iff.mp hx).1 (side_iff.mp hx).2
      (side_iff.mp hy).1 (side_iff.mp hy).2, hz, hn, hx, hy⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image S
    (fun z => |z.1-p.1| + |z.2-p.2|)
    ⟨q, mem q hq hpq (side_endpoint _ _) (side_endpoint _ _)⟩
  obtain ⟨hzP,hpz,hx,hy⟩ := (Finset.mem_filter.mp hz).2
  refine ⟨z, ⟨hp,hzP,hpz,?_⟩,hx,hy⟩
  intro u hu hux huy
  by_cases hn : p = u
  · exact Or.inl hn.symm
  have hm := hmin u (mem u hu hn (side_trans hx hux) (side_trans hy huy))
  have hx' := side_dist hux
  have hy' := side_dist huy
  exact Or.inr (Prod.ext (hx'.2 (by linarith only [hm,hx'.1,hy'.1]))
    (hy'.2 (by linarith only [hm,hx'.1,hy'.1])))

/-- Visibility at the exact product forces separation of *all* pairs. -/
theorem separation {P : Set Pt} (h : LocalFinite P) (he : VisibleEquality P)
    (p q : Pt) (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    1 / Real.sqrt 5 ≤ |(q.1 - p.1) * (q.2 - p.2)| := by
  obtain ⟨z,hv,hx,hy⟩ := descend h hp hq hpq
  rw [← he p z hv, abs_mul, abs_mul]
  exact mul_le_mul (side_dist hx).1 (side_dist hy).1 (abs_nonneg _) (abs_nonneg _)

lemma two_points {P : Set Pt} (h : BoundedHoles P) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q := by
  obtain ⟨A,hA,hit⟩ := h
  obtain ⟨p,hp,_,hp',_⟩ := hit 0 1 0 (A+1) (by norm_num) (by linarith) (by linarith)
  obtain ⟨q,hq,hq',_⟩ := hit 1 2 0 (A+1) (by norm_num) (by linarith) (by linarith)
  exact ⟨p,hp,q,hq,fun he => (hp'.trans hq').ne (congrArg Prod.fst he)⟩

/-- Coordinate frames are used only for sign changes and interchange. -/
structure Frame (P : Set Pt) (X Y : Pt → ℝ) : Prop where
  loc : localOn P X Y
  holes : holesOn P X Y
  exactProd : ∀ p q : Pt, visOn P X Y p q →
    |(X q - X p) * (Y q - Y p)| = 1 / Real.sqrt 5
  bound : ∀ p q : Pt, p ∈ P → q ∈ P → p ≠ q →
    1 / Real.sqrt 5 ≤ |(X q - X p) * (Y q - Y p)|

variable {P : Set Pt} {X Y : Pt → ℝ} {p q : Pt}

lemma Frame.xy (H : Frame P X Y) (hp : p ∈ P) (hq : q ∈ P) (hn : p ≠ q) :
    X p ≠ X q ∧ Y p ≠ Y q := by
  have h := lt_of_lt_of_le c_pos (H.bound p q hp hq hn)
  constructor
  · intro he
    simp [he] at h
  · intro he
    simp [he] at h

lemma visOn.swap (h : visOn P X Y p q) : visOn P Y X p q :=
  ⟨h.1, h.2.1, h.2.2.1, fun z hz hx hy => h.2.2.2 z hz hy hx⟩

lemma visOn.symm (h : visOn P X Y p q) : visOn P X Y q p :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun z hz hx hy => (h.2.2.2 z hz (Or.symm hx) (Or.symm hy)).symm⟩

lemma Frame.swap (H : Frame P X Y) : Frame P Y X := by
  constructor
  · intro l r b t
    obtain ⟨Q,hQ⟩ := H.loc b t l r
    exact ⟨Q,fun z hz h₁ h₂ h₃ h₄ => hQ z hz h₃ h₄ h₁ h₂⟩
  · obtain ⟨A,hA,hit⟩ := H.holes
    refine ⟨A,hA,?_⟩
    intro l r b t hl hb ha
    rw [mul_comm] at ha
    obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := hit b t l r hb hl ha
    exact ⟨z,hz,h₃,h₄,h₁,h₂⟩
  · intro a b h
    rw [mul_comm]
    exact H.exactProd a b h.swap
  · intro a b ha hb hn
    rw [mul_comm]
    exact H.bound a b ha hb hn

lemma side_neg {a b x : ℝ} : side (-a) (-b) (-x) ↔ side a b x := by
  simp only [side, neg_le_neg_iff]
  exact ⟨fun h => h.elim (fun k => Or.inr k.symm) (fun k => Or.inl k.symm),
    fun h => h.elim (fun k => Or.inr k.symm) (fun k => Or.inl k.symm)⟩

lemma vis_neg : visOn P (fun z => -X z) Y p q ↔ visOn P X Y p q := by
  simp only [visOn,side_neg]

lemma Frame.negX (H : Frame P X Y) : Frame P (fun z => -X z) Y := by
  constructor
  · intro l r b t
    obtain ⟨Q,hQ⟩ := H.loc (-r) (-l) b t
    exact ⟨Q,fun z hz h₁ h₂ h₃ h₄ => hQ z hz (by linarith only [h₂])
      (by linarith only [h₁]) h₃ h₄⟩
  · obtain ⟨A,hA,hit⟩ := H.holes
    refine ⟨A,hA,?_⟩
    intro l r b t hl hb ha
    have ha' : A < (-l - -r) * (t-b) := by linarith only [ha]
    obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := hit (-r) (-l) b t (neg_lt_neg hl) hb ha'
    exact ⟨z,hz,by linarith only [h₂],by linarith only [h₁],h₃,h₄⟩
  · intro a b h
    have h' := H.exactProd a b (vis_neg.mp h)
    rw [show -X b - -X a = -(X b - X a) by ring, neg_mul, abs_neg]
    exact h'
  · intro a b ha hb hn
    rw [show -X b - -X a = -(X b - X a) by ring, neg_mul, abs_neg]
    exact H.bound a b ha hb hn

end Golden.Rigid
end
end PartRigidVisibility

/- Golden.RigidBlocker -/
section PartRigidBlocker
noncomputable section
open scoped Classical
namespace Golden.Rigid

variable {P : Set Pt} {X Y : Pt → ℝ} {p q : Pt}

/-- A bounded empty area gives a point below the edge. Local finiteness
then produces the blocker nearest to it, without an attainment assumption. -/
lemma Frame.blocker (H : Frame P X Y) (hx : X p < X q) :
    ∃ z ∈ P, X p < X z ∧ X z < X q ∧ Y z < Y p ∧
      ∀ a ∈ P, X p < X a → X a < X q → Y a < Y p → Y a ≤ Y z := by
  obtain ⟨A,hA,hit⟩ := H.holes
  let d := (A+1) / (X q - X p)
  have hd : 0 < d := div_pos (by linarith) (sub_pos.mpr hx)
  have harea : A < (X q - X p) * (Y p - (Y p - d)) := by
    rw [sub_sub_cancel]
    have he : (X q - X p) * d = A+1 := mul_div_cancel₀ _ (sub_pos.mpr hx).ne'
    linarith only [he]
  obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := hit (X p) (X q) (Y p - d) (Y p) hx
    (sub_lt_self _ hd) harea
  obtain ⟨Q,hQ⟩ := H.loc (X p) (X q) (Y p - d) (Y p)
  let S := Q.filter fun a => a ∈ P ∧ X p < X a ∧ X a < X q ∧ Y a < Y p
  have hzS : z ∈ S := Finset.mem_filter.mpr
    ⟨hQ z hz h₁.le h₂.le h₃.le h₄.le,hz,h₁,h₂,h₄⟩
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image S Y ⟨z,hzS⟩
  obtain ⟨hbP,hb₁,hb₂,hb₃⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨b,hbP,hb₁,hb₂,hb₃,?_⟩
  intro a ha ha₁ ha₂ ha₃
  rcases le_total (Y a) (Y z) with h|h
  · exact h.trans (hm z hzS)
  · exact hm a (Finset.mem_filter.mpr
      ⟨hQ a ha ha₁.le ha₂.le (h₃.le.trans h) ha₃.le,ha,ha₁,ha₂,ha₃⟩)

lemma side_order {a b x : ℝ} (hab : a < b) (h : side a b x) :
    a ≤ x ∧ x ≤ b := by
  simpa only [min_eq_left hab.le, max_eq_right hab.le] using side_iff.mp h

lemma Frame.lower_visible (H : Frame P X Y) (hv : visOn P X Y p q) (hy : Y p < Y q)
    {z : Pt} (hz : z ∈ P) (h₁ : X p < X z) (h₂ : X z < X q) (h₃ : Y z < Y p)
    (hm : ∀ a ∈ P, X p < X a → X a < X q → Y a < Y p → Y a ≤ Y z) :
    visOn P X Y p z ∧ visOn P X Y z q := by
  constructor
  · refine ⟨hv.1,hz,fun h => h₁.ne (congrArg X h),?_⟩
    intro a ha hax hay
    by_cases hap : a = p
    · exact Or.inl hap
    by_cases haz : a = z
    · exact Or.inr haz
    have hxp := (H.xy hv.1 ha (Ne.symm hap)).1
    have hyp := (H.xy ha hv.1 hap).2
    have hyz := (H.xy hz ha (Ne.symm haz)).2
    have hx' := side_order h₁ hax
    have hy' := side_order h₃ (Or.symm hay)
    have h := hm a ha (lt_of_le_of_ne hx'.1 hxp) (hx'.2.trans_lt h₂)
      (lt_of_le_of_ne hy'.2 hyp)
    exact (hyz (le_antisymm hy'.1 h)).elim
  · refine ⟨hz,hv.2.1,fun h => h₂.ne (congrArg X h),?_⟩
    intro a ha hax hay
    by_cases haq : a = q
    · exact Or.inr haq
    by_cases haz : a = z
    · exact Or.inl haz
    have hxq := (H.xy ha hv.2.1 haq).1
    have hyz := (H.xy hz ha (Ne.symm haz)).2
    have hx' := side_order h₂ hax
    have hy' := side_order (h₃.trans hy) hay
    have hpa := h₁.trans_le hx'.1
    rcases lt_or_ge (Y a) (Y p) with hl|hl
    · have h := hm a ha hpa (lt_of_le_of_ne hx'.2 hxq) hl
      exact (hyz (le_antisymm hy'.1 h)).elim
    · rcases hv.2.2.2 a ha (Or.inl ⟨hpa.le,hx'.2⟩) (Or.inl ⟨hl,hy'.2⟩) with he|he
      · exact (hpa.ne (congrArg X he.symm)).elim
      · exact Or.inr he

/-- Compute the lower blocker on a northeast edge using all three products. -/
lemma Frame.northEast (H : Frame P X Y) (hv : visOn P X Y p q)
    (hx : X p < X q) (hy : Y p < Y q) :
    ∃ z, visOn P X Y p z ∧ X z - X p = (phi - 1) * (X q - X p) ∧
      Y z - Y p = -phi * (Y q - Y p) := by
  obtain ⟨z,hz,h₁,h₂,h₃,hm⟩ := H.blocker hx
  obtain ⟨hpz,hzq⟩ := H.lower_visible hv hy hz h₁ h₂ h₃ hm
  have he := H.exactProd p q hv
  have he₁ := H.exactProd p z hpz
  have he₂ := H.exactProd z q hzq
  rw [abs_of_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))] at he
  rw [abs_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h₁) (sub_neg.mpr h₃))] at he₁
  rw [abs_of_pos (mul_pos (sub_pos.mpr h₂) (sub_pos.mpr (h₃.trans hy)))] at he₂
  have h := blocker_algebra (u := X z - X p)
    (sub_pos.mpr hx) (sub_pos.mpr hy) (sub_pos.mpr h₃)
    (by linarith only [he,he₁]) (by linarith only [he,he₂])
  exact ⟨z,hpz,h.1,by linarith only [h.2]⟩

lemma Frame.north (H : Frame P X Y) (hv : visOn P X Y p q) (hy : Y p < Y q) :
    ∃ z, visOn P X Y p z ∧ X z - X p = (phi - 1) * (X q - X p) ∧
      Y z - Y p = -phi * (Y q - Y p) := by
  rcases lt_or_gt_of_ne (H.xy hv.1 hv.2.1 hv.2.2.1).1 with hx|hx
  · exact H.northEast hv hx hy
  · obtain ⟨z,hz,h₁,h₂⟩ := H.negX.northEast (vis_neg.mpr hv) (neg_lt_neg hx) hy
    exact ⟨z,vis_neg.mp hz,by linarith only [h₁],h₂⟩

lemma Frame.next (H : Frame P X Y) (hv : visOn P X Y p q) :
    ∃ z, visOn P X Y p z ∧ X z - X p = (phi - 1) * (X q - X p) ∧
      Y z - Y p = -phi * (Y q - Y p) := by
  rcases lt_or_gt_of_ne (H.xy hv.1 hv.2.1 hv.2.2.1).2 with hy|hy
  · exact H.north hv hy
  · have hv' : visOn P X (fun z => -Y z) p q := (vis_neg.mpr hv.swap).swap
    obtain ⟨z,hz,h₁,h₂⟩ := H.swap.negX.swap.north hv' (neg_lt_neg hy)
    exact ⟨z,(vis_neg.mp hz.swap).swap,h₁,by linarith only [h₂]⟩

end Golden.Rigid
end
end PartRigidBlocker

/- Golden.Rigid -/
section PartRigid
noncomputable section
namespace Golden.Rigid

abbrev Plane (P : Set Pt) := Frame P Prod.fst Prod.snd
def Step (P : Set Pt) (p e : Pt) := Visible P p (move p e)

variable {P : Set Pt} {p q e : Pt}

lemma Step.entry (h : Step P p e) : p ∈ P := h.1

lemma Step.back (h : Step P p e) : Step P (move p e) (rev e) := by
  unfold Step Visible
  rw [move_rev]
  exact visOn.symm h

lemma Step.inv (h : Step P p e) (H : Plane P) : Step P p (Minv e) := by
  obtain ⟨z,hz,hx,hy⟩ := H.next h
  have he : z = move p (Minv e) := by
    apply Prod.ext <;> dsimp [move, Minv] at hx hy ⊢ <;> linarith only [hx,hy]
  rw [Step,← he]
  exact hz

lemma Step.negM (h : Step P p e) (H : Plane P) : Step P p (rev (M e)) := by
  obtain ⟨z,hz,hx,hy⟩ := H.swap.next (visOn.swap h)
  have he : z = move p (rev (M e)) := by
    apply Prod.ext <;> dsimp [move, rev, M] at hx hy ⊢ <;> linarith only [hx,hy]
  rw [Step,← he]
  exact hz.swap

lemma Step.opposite (h : Step P p e) (H : Plane P) : Step P p (rev e) := by
  simpa only [M_inv] using (h.inv H).negM H

lemma Step.forward (h : Step P p e) (H : Plane P) : Step P p (M e) := by
  simpa only [rev_rev] using (h.negM H).opposite H

lemma Step.along (h : Step P p e) (H : Plane P) : Step P (move p e) e := by
  simpa only [rev_rev] using h.back.opposite H

lemma Step.against (h : Step P p e) (H : Plane P) : Step P (move p (rev e)) e := by
  simpa only [rev_rev] using (h.opposite H).back

lemma Step.across (h : Step P p e) (H : Plane P) : Step P (move p (M e)) e := by
  simpa only [inv_M] using ((h.forward H).along H).inv H

lemma Step.across_rev (h : Step P p e) (H : Plane P) :
    Step P (move p (rev (M e))) e := by
  simpa only [inv_M] using ((h.forward H).against H).inv H

lemma Step.positive (h : Step P p e) (H : Plane P) :
    ∃ d : Pt, Step P p d ∧ 0 < d.1 ∧ 0 < d.2 := by
  have chooseY (u : Pt) (hu : Step P p u) (hx : 0 < u.1) :
      ∃ d : Pt, Step P p d ∧ 0 < d.1 ∧ 0 < d.2 := by
    have h₀ : u.2 ≠ 0 := by
      intro he
      apply (H.xy hu.1 hu.2.1 hu.2.2.1).2
      simp [move,he]
    rcases lt_or_gt_of_ne h₀ with hn|hp
    · exact ⟨M u,hu.forward H,mul_pos (by linarith [phi_gt]) hx,
        mul_pos_of_neg_of_neg (sub_neg.mpr phi_gt) hn⟩
    · exact ⟨u,hu,hx,hp⟩
  have h₀ : e.1 ≠ 0 := by
    intro he
    apply (H.xy h.1 h.2.1 h.2.2.1).1
    simp [move,he]
  rcases lt_or_gt_of_ne h₀ with hn|hp
  · exact chooseY (rev e) (h.opposite H) (neg_pos.mpr hn)
  · exact chooseY e h hp

/-- Starting from a single edge, walk every integer displacement. -/
theorem Step.generated (h : Step P p e) (H : Plane P) (i j : ℤ) :
    cell p e i j ∈ P := by
  have rows (m : ℤ) : Step P (cell p e m 0) e := by
    induction m using Int.induction_on with
    | zero => simpa [cell] using h
    | succ k ih =>
      rw [Int.cast_add,Int.cast_one,cell_incr₁]
      exact ih.along H
    | pred k ih =>
      rw [Int.cast_sub,Int.cast_one,cell_decr₁]
      exact ih.against H
  suffices Step P (cell p e i j) e from this.entry
  induction j using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact rows i
  | succ k ih =>
    rw [Int.cast_add,Int.cast_one,cell_incr₂]
    exact ih.across H
  | pred k ih =>
    rw [Int.cast_sub,Int.cast_one,cell_decr₂]
    exact ih.across_rev H

/-- Rounding both coefficients in the edge basis excludes extra points. -/
theorem Step.no_extras (h : Step P p e) (H : Plane P) (hx : 0 < e.1) (hy : 0 < e.2)
    {z : Pt} (hz : z ∈ P) : ∃ i j : ℤ, cell p e i j = z := by
  have he : |e.1 * e.2| = 1 / Real.sqrt 5 := by
    simpa [move] using H.exactProd p (move p e) h
  obtain ⟨a,b,hz'⟩ := cell_span p e z hx hy
  obtain ⟨i,hi⟩ := round_int a
  obtain ⟨j,hj⟩ := round_int b
  refine ⟨i,j,?_⟩
  by_contra hn
  have hl := H.bound _ _ (h.generated H i j) hz hn
  rw [← hz'] at hl
  rw [cell_product, abs_mul, he] at hl
  have hb := mul_lt_mul_of_pos_left (cell_residual hi hj) c_pos
  rw [mul_one] at hb
  exact (not_lt.mpr hl) hb

lemma Step.as_golden (h : Step P p e) (H : Plane P) (hx : 0 < e.1) (hy : 0 < e.2)
    (i j : ℤ) : cell p e i j = goldenPoint p e.1 (i,j) := by
  have he : |e.1 * e.2| = 1 / Real.sqrt 5 := by
    simpa [move] using H.exactProd p (move p e) h
  rw [abs_of_pos (mul_pos hx hy)] at he
  have hc := (eq_div_iff root_pos.ne').mp he
  apply Prod.ext
  · rfl
  · dsimp only [cell,goldenPoint]
    congr 1
    rw [eq_div_iff (mul_pos hx root_pos).ne']
    linarith only [congrArg (fun a : ℝ => a * (i + (j : ℝ)*(1-phi))) hc]

theorem classify (P : Set Pt) (hf : LocalFinite P) (hb : BoundedHoles P)
    (he : VisibleEquality P) :
    ∃ u : Pt, ∃ s : ℝ, 0 < s ∧ P = Set.range (goldenPoint u s) := by
  have H : Plane P := ⟨hf,hb,he,separation hf he⟩
  obtain ⟨p,hp,q,hq,hpq⟩ := two_points hb
  obtain ⟨z,hv,_⟩ := descend hf hp hq hpq
  have h : Step P p (z.1-p.1,z.2-p.2) := by
    unfold Step
    have hm : move p (z.1-p.1,z.2-p.2) = z := by
      apply Prod.ext <;> dsimp [move] <;> ring
    rw [hm]
    exact hv
  obtain ⟨e,hpe,hx,hy⟩ := h.positive H
  refine ⟨p,e.1,hx,Set.ext ?_⟩
  intro x
  constructor
  · intro hxp
    obtain ⟨i,j,hij⟩ := hpe.no_extras H hx hy hxp
    exact ⟨(i,j),(hpe.as_golden H hx hy i j).symm.trans hij⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    rw [← hpe.as_golden H hx hy]
    exact hpe.generated H i j

theorem verified : Claim := classify

end Golden.Rigid
end
end PartRigid

/- Golden.RigidLaw -/
section PartRigidLaw
noncomputable section
open scoped Classical
namespace Golden.Rigid

/-- The action of a simple counting measure. The finite index set may
depend on the compactly supported test. -/
def Counting (P : Set Pt) (L : (Pt → ℝ) → ℝ) : Prop :=
  ∀ f : Pt → ℝ, Test f → ∃ Q : Finset Pt, (∀ z ∈ Q, z ∈ P) ∧
    (∀ z ∈ P, z ∉ Q → f z = 0) ∧ L f = ∑ z ∈ Q, f z

lemma golden_injective (p : Pt) {s : ℝ} (hs : 0 < s) :
    Function.Injective (goldenPoint p s) := by
  intro i j h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only [goldenPoint] at hx hy
  have h₁ := mul_left_cancel₀ hs.ne' (add_left_cancel hx)
  have h₂ := congrArg (fun a : ℝ => a * (s * Real.sqrt 5)) (add_left_cancel hy)
  rw [div_mul_cancel₀ _ (mul_pos hs root_pos).ne',
      div_mul_cancel₀ _ (mul_pos hs root_pos).ne'] at h₂
  have hz : ((i.2 : ℝ) - j.2) * (2 * phi - 1) = 0 := by linarith only [h₁,h₂]
  have hn : 2 * phi - 1 ≠ 0 := by linarith [phi_gt]
  have hj := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
  rw [hj] at h₁
  exact Prod.ext (Int.cast_injective (add_right_cancel h₁)) (Int.cast_injective hj)

theorem lawOfCounting {P : Set Pt} {L : (Pt → ℝ) → ℝ} (hf : LocalFinite P)
    (hb : BoundedHoles P) (he : VisibleEquality P) (hc : Counting P L) :
    GoldenLawSupport L := by
  obtain ⟨u,s,hs,hP⟩ := classify P hf hb he
  let g := goldenPoint u s
  let a := Function.invFun g
  have left : Function.LeftInverse a g :=
    Function.leftInverse_invFun (golden_injective u hs)
  have right (z : Pt) (hz : z ∈ P) : g (a z) = z := by
    rw [hP] at hz
    obtain ⟨i,rfl⟩ := hz
    exact congrArg g (left i)
  refine ⟨u,s,hs,?_⟩
  intro f ht
  obtain ⟨Q,hQ,hzero,hL⟩ := hc f ht
  refine ⟨Q.image a,?_,?_⟩
  · intro i hi
    apply hzero (g i)
    · rw [hP]
      exact ⟨i,rfl⟩
    · intro hz
      exact hi (Finset.mem_image.mpr ⟨g i,hz,left i⟩)
  · have hInj : Set.InjOn a (↑Q : Set Pt) := by
      intro z hz w hw heq
      exact (right z (hQ z hz)).symm.trans ((congrArg g heq).trans (right w (hQ w hw)))
    rw [hL, Finset.sum_image hInj]
    refine Finset.sum_congr rfl ?_
    intro z hz
    exact congrArg f (right z (hQ z hz)).symm

end Golden.Rigid
end
end PartRigidLaw

/- Golden.RigidWindow -/
section PartRigidWindow
/-!
Gluing exact finite restrictions. Visibility in a closed box is tested
only when its two endpoints lie strictly inside the observation window.
No compatibility of the various witnesses Q is assumed.
-/

noncomputable section
open scoped Classical
namespace Golden.Rigid

def radius (z : Pt) := distMax z (0,0)
def InCore (R : ℝ) (f : Pt → ℝ) := ∀ z : Pt, R ≤ radius z → f z = 0
def tent (p : Pt) (r : ℝ) (z : Pt) := max 0 (r - distMax p z)

def support (L : (Pt → ℝ) → ℝ) : Set Pt :=
  {p | ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ L (tent p r) ≠ 0}

structure Window (L : (Pt → ℝ) → ℝ) (R : ℝ) (Q : Finset Pt) : Prop where
  tests : ∀ f : Pt → ℝ, Test f → InCore R f → L f = ∑ z ∈ Q, f z
  hit : ∀ l r b t : ℝ, -R < l → r < R → -R < b → t < R →
    l < r → b < t → 3 < (r-l)*(t-b) →
    ∃ z ∈ Q, l < z.1 ∧ z.1 < r ∧ b < z.2 ∧ z.2 < t
  products : ∀ p q : Pt, radius p < R → radius q < R → Visible (↑Q) p q →
    |(q.1-p.1)*(q.2-p.2)| = 1 / Real.sqrt 5

def Windows (L : (Pt → ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ Q : Finset Pt, Window L R Q

lemma dist_nonneg (p q : Pt) : 0 ≤ distMax p q :=
  (abs_nonneg _).trans (le_max_left _ _)

lemma dist_symm (p q : Pt) : distMax p q = distMax q p := by
  unfold distMax
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]

lemma dist_triangle (p q z : Pt) : distMax p z ≤ distMax p q + distMax q z := by
  unfold distMax
  apply max_le
  · exact (abs_sub_le _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma dist_pos {p q : Pt} (h : q ≠ p) : 0 < distMax p q := by
  by_contra! hn
  obtain ⟨hx,hy⟩ := max_le_iff.mp hn
  exact h (Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hx)).symm
    (sub_eq_zero.mp (abs_nonpos_iff.mp hy)).symm)

lemma radius_lt {R : ℝ} {z : Pt} : radius z < R ↔
    (-R < z.1 ∧ z.1 < R) ∧ (-R < z.2 ∧ z.2 < R) := by
  simp only [radius,distMax,sub_zero,max_lt_iff,abs_lt]

lemma radius_bound (l r b t : ℝ) :
    ∃ R : ℝ, 0 < R ∧ -R < l ∧ r < R ∧ -R < b ∧ t < R := by
  refine ⟨max (max |l| |r|) (max |b| |t|) + 1,?_⟩
  have hl := (le_max_left |l| |r|).trans (le_max_left (max |l| |r|) (max |b| |t|))
  have hr := (le_max_right |l| |r|).trans (le_max_left (max |l| |r|) (max |b| |t|))
  have hb := (le_max_left |b| |t|).trans (le_max_right (max |l| |r|) (max |b| |t|))
  have ht := (le_max_right |b| |t|).trans (le_max_right (max |l| |r|) (max |b| |t|))
  refine ⟨by linarith [abs_nonneg l],by linarith [neg_le_abs l],
    by linarith [le_abs_self r],by linarith [neg_le_abs b],by linarith [le_abs_self t]⟩

lemma tent_zero {p q : Pt} {r : ℝ} (h : r ≤ distMax p q) : tent p r q = 0 :=
  max_eq_left (sub_nonpos.mpr h)

lemma tent_core {p : Pt} {r R : ℝ} (h : radius p + r ≤ R) :
    InCore R (tent p r) := by
  intro z hz
  apply tent_zero
  have hu : radius z ≤ distMax p z + radius p := by
    rw [dist_symm p z]
    exact dist_triangle z p (0,0)
  linarith only [h,hz,hu]

lemma tent_test (p : Pt) {r : ℝ} (hr : 0 < r) : Test (tent p r) := by
  have hp : 0 ≤ radius p := dist_nonneg _ _
  refine ⟨?_,radius p+r,add_pos_of_nonneg_of_pos hp hr,
    fun z hz => tent_core (R:=radius p+r) (le_refl _) z hz.le⟩
  intro a ε hε
  refine ⟨ε,hε,?_⟩
  intro b hb
  have h₁ := dist_triangle p a b
  have h₂ := dist_triangle p b a
  rw [dist_symm b a] at h₂
  unfold tent
  rw [abs_lt]
  constructor
  · rw [lt_sub_comm]
    exact max_lt (by linarith [le_max_left 0 (r-distMax p a)])
      (by linarith [le_max_right 0 (r-distMax p a)])
  · rw [sub_lt_iff_lt_add]
    exact max_lt (by linarith [le_max_left 0 (r-distMax p b)])
      (by linarith [le_max_right 0 (r-distMax p b)])

lemma finite_gap (Q : Finset Pt) (p : Pt) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ Q, z ≠ p → d ≤ distMax p z := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert q Q _ ih =>
    obtain ⟨d,hd,hQ⟩ := ih
    by_cases h : q = p
    · subst q
      refine ⟨d,hd,?_⟩
      intro z hz hn
      exact hQ z ((Finset.mem_insert.mp hz).resolve_left hn) hn
    · refine ⟨min d (distMax p q),lt_min hd (dist_pos h),?_⟩
      intro z hz hn
      rcases Finset.mem_insert.mp hz with rfl|h'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hQ z h' hn)

variable {R : ℝ} {L : (Pt → ℝ) → ℝ} {Q : Finset Pt} {p : Pt}

lemma Window.compat (hw : Window L R Q) (hp : radius p < R) :
    p ∈ support L ↔ p ∈ Q := by
  obtain ⟨d,hd,hgap⟩ := finite_gap Q p
  have h₀ : 0 < min d (R - radius p) := lt_min hd (sub_pos.mpr hp)
  constructor
  · intro hs
    obtain ⟨r,hr,hsmall,hL⟩ := hs _ h₀
    obtain ⟨hrd,hR⟩ := lt_min_iff.mp hsmall
    by_contra hn
    apply hL
    rw [hw.tests _ (tent_test p hr) (tent_core (by linarith only [hR]))]
    apply Finset.sum_eq_zero
    intro z hz
    exact tent_zero (hrd.le.trans (hgap z hz (by intro he; exact hn (he ▸ hz))))
  · intro hq ε hε
    obtain ⟨r,hr,hsmall⟩ := exists_between (lt_min hε h₀)
    obtain ⟨hre,hrest⟩ := lt_min_iff.mp hsmall
    obtain ⟨hrd,hR⟩ := lt_min_iff.mp hrest
    refine ⟨r,hr,hre,?_⟩
    rw [hw.tests _ (tent_test p hr) (tent_core (by linarith only [hR]))]
    have ht : tent p r p = r := by simp [tent,distMax,max_eq_right hr.le]
    rw [Finset.sum_eq_single_of_mem p hq,ht]
    · exact hr.ne'
    · exact fun z hz hn => tent_zero (hrd.le.trans (hgap z hz hn))

theorem Windows.localFinite (h : Windows L) : LocalFinite (support L) := by
  intro l r b t
  obtain ⟨R,hR,h₁,h₂,h₃,h₄⟩ := radius_bound l r b t
  obtain ⟨Q,hw⟩ := h R hR
  refine ⟨Q,?_⟩
  intro z hz hl hr hb ht
  exact (hw.compat (radius_lt.mpr ⟨⟨h₁.trans_le hl,hr.trans_lt h₂⟩,
    ⟨h₃.trans_le hb,ht.trans_lt h₄⟩⟩)).mp hz

theorem Windows.boundedHoles (h : Windows L) : BoundedHoles (support L) := by
  refine ⟨3,by norm_num,?_⟩
  intro l r b t hl hb ha
  obtain ⟨R,hR,h₁,h₂,h₃,h₄⟩ := radius_bound l r b t
  obtain ⟨Q,hw⟩ := h R hR
  obtain ⟨z,hz,hl',hr',hb',ht'⟩ := hw.hit l r b t h₁ h₂ h₃ h₄ hl hb ha
  have hzr : radius z < R := radius_lt.mpr
    ⟨⟨h₁.trans hl',hr'.trans h₂⟩,⟨h₃.trans hb',ht'.trans h₄⟩⟩
  exact ⟨z,(hw.compat hzr).mpr hz,hl',hr',hb',ht'⟩

theorem Windows.visibleEquality (h : Windows L) : VisibleEquality (support L) := by
  intro a b hv
  obtain ⟨R,hR,h₁,h₂,h₃,h₄⟩ := radius_bound (min a.1 b.1) (max a.1 b.1)
    (min a.2 b.2) (max a.2 b.2)
  obtain ⟨Q,hw⟩ := h R hR
  have bound (z : Pt) (hx : side a.1 b.1 z.1) (hy : side a.2 b.2 z.2) : radius z < R :=
    radius_lt.mpr ⟨⟨h₁.trans_le (side_iff.mp hx).1,(side_iff.mp hx).2.trans_lt h₂⟩,
      ⟨h₃.trans_le (side_iff.mp hy).1,(side_iff.mp hy).2.trans_lt h₄⟩⟩
  have ha := bound a (Or.symm (side_endpoint _ _)) (Or.symm (side_endpoint _ _))
  have hb := bound b (side_endpoint _ _) (side_endpoint _ _)
  apply hw.products a b ha hb
  refine ⟨(hw.compat ha).mp hv.1,(hw.compat hb).mp hv.2.1,hv.2.2.1,?_⟩
  intro z hz hx hy
  exact hv.2.2.2 z ((hw.compat (bound z hx hy)).mpr hz) hx hy

theorem Windows.counting (h : Windows L) : Counting (support L) L := by
  intro f hf
  obtain ⟨r,hr,hz⟩ := hf.2
  obtain ⟨Q,hw⟩ := h (r+1) (by linarith)
  have hi : InCore (r+1) f := by
    intro z hzr
    exact hz z (show r < radius z by linarith)
  refine ⟨Q.filter (fun z => radius z < r+1),?_,?_,?_⟩
  · intro z hq
    obtain ⟨hq',hn⟩ := Finset.mem_filter.mp hq
    exact (hw.compat hn).mpr hq'
  · intro z hs hn
    apply hi
    exact le_of_not_gt (fun hl => hn (Finset.mem_filter.mpr ⟨(hw.compat hl).mp hs,hl⟩))
  · rw [hw.tests f hf hi]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hq hn
    exact hi z (le_of_not_gt fun hl => hn (Finset.mem_filter.mpr ⟨hq,hl⟩))

theorem Windows.golden (h : Windows L) : GoldenLawSupport L :=
  lawOfCounting h.localFinite h.boundedHoles h.visibleEquality h.counting

end Golden.Rigid
end
end PartRigidWindow

/- Golden.RigidApprox -/
section PartRigidApprox
noncomputable section
open scoped Classical
namespace Golden.Rigid

/-- The finite witness may depend on the simultaneous test family and tolerance.
It suffices to control edges with both endpoints in the open core. -/
structure Good (L : (Pt → ℝ) → ℝ) (R d : ℝ) (F : Finset (Pt → ℝ))
    (ε : ℝ) (Q : Finset Pt) : Prop where
  bounded : ∀ z ∈ Q, radius z ≤ R + 1
  sep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → d ≤ distMax p q
  hit : ∀ l r b t : ℝ, -R < l → r < R → -R < b → t < R →
    l < r → b < t → (5/2 : ℝ) < (r-l)*(t-b) →
    ∃ z ∈ Q, l < z.1 ∧ z.1 < r ∧ b < z.2 ∧ z.2 < t
  products : ∀ p q : Pt, radius p < R → radius q < R → Visible (↑Q) p q →
    abs (|(q.1-p.1)*(q.2-p.2)| - 1 / Real.sqrt 5) < ε
  tests : ∀ f ∈ F, |(∑ z ∈ Q, f z) - L f| < ε

def Approximable (L : (Pt → ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ d : ℝ, 0 < d ∧
    ∀ F : Finset (Pt → ℝ), (∀ f ∈ F, Test f ∧ InCore R f) →
    ∀ ε : ℝ, 0 < ε → ∃ Q : Finset Pt, Good L R d F ε Q

lemma sum_crop {R : ℝ} {f : Pt → ℝ} (hf : InCore R f) (Q : Finset Pt) :
    (∑ z ∈ Q.filter (fun z => radius z ≤ R + 1), f z) = ∑ z ∈ Q, f z := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hn
  apply hf
  by_contra! hl
  exact hn (Finset.mem_filter.mpr ⟨hz,by linarith⟩)

lemma sum_crop_image {ι : Type*} {R : ℝ} {f : Pt → ℝ} (hf : InCore R f)
    (P : Finset ι) (g : ι → Pt) (hg : Set.InjOn g (↑P : Set ι)) :
    (∑ z ∈ (P.image g).filter (fun z => radius z ≤ R + 1), f z) =
      ∑ x ∈ P, f (g x) := by
  rw [sum_crop hf,Finset.sum_image hg]

end Golden.Rigid
end
end PartRigidApprox

/- Golden.SweepLocalCrop -/
section PartSweepLocalCrop
noncomputable section
open scoped Classical
namespace Golden.Sweep

open Rigid

variable {P : Finset Pt} {s R d : ℝ} {z p q : Pt}

/-- Actual points in the buffered observation window. -/
def crop (P : Finset Pt) (s : ℝ) (z : Pt) (R : ℝ) : Finset Pt :=
  (P.image (zoom s z)).filter fun p => radius p ≤ R + 1

theorem zoom_radius (hs : 0 < s) (p z : Pt) :
    radius (zoom s z p) = s * distMax p z := by
  simp only [radius,distMax,zoom,sub_zero,abs_mul,abs_of_pos hs,mul_max_of_nonneg _ _ hs.le]

theorem zoom_le_iff (hs : 0 < s) :
    radius (zoom s z p) ≤ R ↔ distMax p z ≤ R * (1/s) := by
  rw [zoom_radius hs, one_div, ← div_eq_mul_inv, le_div_iff₀' hs]

theorem crop_bounded (hp : p ∈ crop P s z R) : radius p ≤ R + 1 :=
  (Finset.mem_filter.mp hp).2

theorem crop_tests (hs : 0 < s) (P : Finset Pt) (z : Pt)
    {f : Pt → ℝ} (hf : InCore R f) :
    ∑ y ∈ crop P s z R, f y = ∑ p ∈ P, f (zoom s z p) :=
  sum_crop_image hf P (zoom s z) (zoom_injective hs z).injOn

theorem crop_sample (hP : 0 < P.card) (z : Pt) {f : Pt → ℝ} (hf : InCore R f) :
    ∑ y ∈ crop P (Real.sqrt P.card) z R, f y = sample P z f :=
  crop_tests (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hP)) P z hf

theorem crop_sep (hs : 0 < s) (hR : 0 ≤ R)
    (hsep : SepXY P z (3 * R + 10) (1/s) d)
    (hp : p ∈ crop P s z R) (hq : q ∈ crop P s z R) (hne : p ≠ q) :
    d ≤ distMax p q := by
  obtain ⟨hp,hrp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,hrq⟩ := Finset.mem_filter.mp hq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
  have h := (hsep a ha b hb (fun e => hne (e ▸ rfl))
    ((zoom_le_iff hs).mp (hrp.trans (by linarith)))
    ((zoom_le_iff hs).mp (hrq.trans (by linarith)))).1
  rw [one_div, ← div_eq_mul_inv, div_le_iff₀' hs] at h
  refine h.trans (le_trans ?_ (le_max_left _ _))
  dsimp only [zoom]
  rw [show s * (a.1 - z.1) - s * (b.1 - z.1) = s * (a.1 - b.1) by ring,
      abs_mul, abs_of_pos hs, abs_sub_comm]

theorem crop_hit (hs : 0 < s) (hz : LocalInterior z R (1/s))
    (hdisp : disp P * s^2 < 5/2) {l r b t : ℝ}
    (hl : -R < l) (hr : r < R) (hb : -R < b) (ht : t < R)
    (hlr : l < r) (hbt : b < t) (ha : 5/2 < (r - l) * (t - b)) :
    ∃ p ∈ crop P s z R, l < p.1 ∧ p.1 < r ∧ b < p.2 ∧ p.2 < t := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := hz
  have h₀ : 0 < 1 / s := one_div_pos.mpr hs
  have hxl : 0 ≤ z.1 + l / s := by
    rw [div_eq_mul_one_div]
    linarith [mul_lt_mul_of_pos_right hl h₀]
  have hxr : z.1 + r / s ≤ 1 := by
    rw [div_eq_mul_one_div]
    linarith [mul_lt_mul_of_pos_right hr h₀]
  have hyb : 0 ≤ z.2 + b / s := by
    rw [div_eq_mul_one_div]
    linarith [mul_lt_mul_of_pos_right hb h₀]
  have hyt : z.2 + t / s ≤ 1 := by
    rw [div_eq_mul_one_div]
    linarith [mul_lt_mul_of_pos_right ht h₀]
  have hx : z.1 + l / s < z.1 + r / s := by
    exact add_lt_add_right (div_lt_div_of_pos_right hlr hs) _
  have hy : z.2 + b / s < z.2 + t / s := by
    exact add_lt_add_right (div_lt_div_of_pos_right hbt hs) _
  by_contra h
  have hv : Vacant P (z.1 + l/s) (z.1 + r/s) (z.2 + b/s) (z.2 + t/s) := by
    intro p hp hp₁ hp₂ hp₃ hp₄
    have h₁ : l < (zoom s z p).1 :=
      (div_lt_iff₀' hs).mp (lt_sub_iff_add_lt'.mpr hp₁)
    have h₂ : (zoom s z p).1 < r :=
      (lt_div_iff₀' hs).mp (sub_lt_iff_lt_add'.mpr hp₂)
    have h₃ : b < (zoom s z p).2 :=
      (div_lt_iff₀' hs).mp (lt_sub_iff_add_lt'.mpr hp₃)
    have h₄ : (zoom s z p).2 < t :=
      (lt_div_iff₀' hs).mp (sub_lt_iff_lt_add'.mpr hp₄)
    have hrad : radius (zoom s z p) < R :=
      radius_lt.mpr ⟨⟨hl.trans h₁,h₂.trans hr⟩,⟨hb.trans h₃,h₄.trans ht⟩⟩
    exact h ⟨_,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem (zoom s z) hp,by linarith⟩,h₁,h₂,h₃,h₄⟩
  have harea := area_le_disp hxl hx hxr hyb hy hyt hv
  have heq : (z.1 + r/s - (z.1 + l/s)) * (z.2 + t/s - (z.2 + b/s)) * s^2 =
      (r - l) * (t - b) := by field_simp; ring
  exact ha.not_ge (heq.symm.le.trans ((mul_le_mul_of_nonneg_right harea
    (sq_nonneg s)).trans hdisp.le))

private theorem side_core {x y a : ℝ} (h : side x y a)
    (hx : -R < x ∧ x < R) (hy : -R < y ∧ y < R) : -R < a ∧ a < R := by
  rcases h with h | h
  · exact ⟨hx.1.trans_le h.1,h.2.trans_lt hy.2⟩
  · exact ⟨hy.1.trans_le h.1,h.2.trans_lt hx.2⟩

private theorem side_zoom (hs : 0 < s) {x y a : ℝ} (h : side x y a) (b : ℝ) :
    side (s * (x - b)) (s * (y - b)) (s * (a - b)) := by
  rcases h with h | h
  · exact Or.inl ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right h.1 b) hs.le,
      mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 b) hs.le⟩
  · exact Or.inr ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right h.1 b) hs.le,
      mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 b) hs.le⟩

theorem edge_of_zoom_visible (hs : 0 < s) (hp : p ∈ P) (hq : q ∈ P)
    (hrp : radius (zoom s z p) < R) (hrq : radius (zoom s z q) < R)
    (hv : Visible (↑(crop P s z R)) (zoom s z p) (zoom s z q)) (hx : p.1 < q.1) :
    (p,q) ∈ edges P := by
  refine mem_edges.mpr ⟨hp,hq,hx,?_⟩
  intro b hb hb₁
  by_contra! hn
  have hy : side p.2 q.2 b.2 := side_iff.mpr ⟨hn.1,hn.2⟩
  have hsx : side (zoom s z p).1 (zoom s z q).1 (zoom s z b).1 :=
    side_zoom hs (Or.inl ⟨hb₁.1.le,hb₁.2.le⟩) z.1
  have hsy : side (zoom s z p).2 (zoom s z q).2 (zoom s z b).2 := side_zoom hs hy z.2
  have hrb : radius (zoom s z b) < R :=
    radius_lt.mpr ⟨side_core hsx (radius_lt.mp hrp).1 (radius_lt.mp hrq).1,
      side_core hsy (radius_lt.mp hrp).2 (radius_lt.mp hrq).2⟩
  have hbc : zoom s z b ∈ crop P s z R :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (zoom s z) hb,by linarith⟩
  rcases hv.2.2.2 _ hbc hsx hsy with h | h
  · exact hb₁.1.ne (congrArg Prod.fst (zoom_injective hs z h).symm)
  · exact hb₁.2.ne (congrArg Prod.fst (zoom_injective hs z h))

theorem zoom_product (s : ℝ) (z : Pt) (hx : p.1 < q.1) :
    |((zoom s z q).1 - (zoom s z p).1) * ((zoom s z q).2 - (zoom s z p).2)| =
      s^2 * w (p,q) * v (p,q) := by
  rw [v_abs]
  unfold w zoom
  dsimp only
  rw [show (s * (q.1 - z.1) - s * (p.1 - z.1)) *
      (s * (q.2 - z.2) - s * (p.2 - z.2)) =
      (s^2 * (q.1 - p.1)) * (q.2 - p.2) by ring,abs_mul,
      abs_of_nonneg (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hx.le))]

theorem crop_visible (hP : Generic P) (hs : 0 < s)
    (hp : radius p < R) (hq : radius q < R) (hv : Visible (↑(crop P s z R)) p q) :
    ∃ e ∈ edges P, distMax e.1 z ≤ R * (1/s) ∧ distMax e.2 z ≤ R * (1/s) ∧
      |(q.1 - p.1) * (q.2 - p.2)| = s^2 * w e * v e := by
  obtain ⟨a,ha,hap⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv.1).1
  obtain ⟨b,hb,hbq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv.2.1).1
  subst p q
  have hax := (zoom_le_iff hs).mp hp.le
  have hbx := (zoom_le_iff hs).mp hq.le
  have hne : a.1 ≠ b.1 := fun h => hv.2.2.1 (congrArg (zoom s z) (hP.2.1 _ ha _ hb h))
  rcases lt_or_gt_of_ne hne with hx | hx
  · exact ⟨(a,b),edge_of_zoom_visible hs ha hb hp hq hv hx,
      hax,hbx,zoom_product s z hx⟩
  · refine ⟨(b,a),edge_of_zoom_visible hs hb ha hq hp (visOn.symm hv) hx,hbx,hax,?_⟩
    rw [← zoom_product s z hx]
    congr 1
    ring

theorem window_bounds {τ : ℝ} {e : Edge} (hP : Generic P) (hR : 0 ≤ R)
    (hτ : 0 < τ) (hz : LocalInterior z R τ) (hd : d ≤ 1)
    (hsep : SepXY P z (3 * R + 10) τ d) (he : e ∈ edges P)
    (hp : distMax e.1 z ≤ R * τ) (hq : distMax e.2 z ≤ R * τ) :
    v e / τ ≤ 2 * R + 1 ∧ d ≤ (H P e - v e) / τ := by
  constructor
  · rw [div_le_iff₀ hτ,v_abs]
    apply (abs_sub_le e.2.2 z.2 e.1.2).trans
    rw [abs_sub_comm z.2 e.1.2]
    linarith only [(max_le_iff.mp hp).2, (max_le_iff.mp hq).2, hτ]
  · apply (le_div_iff₀ hτ).mpr
    have h := slack_of_sep hP hR hτ hz hd hsep he hp hq
    linarith only [h,(edge_bounds hP he).2.2.2.2.1]

theorem crop_good {L : (Pt → ℝ) → ℝ} {F : Finset (Pt → ℝ)} {ε : ℝ}
    (hP : Generic P) (hs : 0 < s) (hR : 0 ≤ R)
    (hz : LocalInterior z R (1/s)) (hdisp : disp P * s^2 < 5/2)
    (hsep : SepXY P z (3 * R + 10) (1/s) d)
    (hF : ∀ f ∈ F, Test f ∧ InCore R f)
    (hprod : ∀ e ∈ edges P, distMax e.1 z ≤ R * (1/s) → distMax e.2 z ≤ R * (1/s) →
      |s^2 * w e * v e - 1 / Real.sqrt 5| < ε)
    (htest : ∀ f ∈ F, |(∑ p ∈ P, f (zoom s z p)) - L f| < ε) :
    Good L R d F ε (crop P s z R) := by
  refine ⟨fun _ hp => crop_bounded hp, fun _ hp _ hq => crop_sep hs hR hsep hp hq,
    fun _ _ _ _ => crop_hit hs hz hdisp, ?_, ?_⟩
  · intro p q hp hq hv
    obtain ⟨e,he,he₁,he₂,h⟩ := crop_visible hP hs hp hq hv
    rw [h]
    exact hprod e he he₁ he₂
  · intro f hf
    rw [crop_tests hs P z (hF _ hf).2]
    exact htest f hf

end Golden.Sweep
end
end PartSweepLocalCrop

/- Golden.SharpWindow -/
section PartSharpWindow
noncomputable section
open Real
namespace Golden.Sweep

theorem band_control (K d : ℝ) (hK : 0 < K) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset Pt, ∀ a τ : ℝ, Generic P → disp P ≤ a → 0 < τ →
      ∀ e ∈ edges P, v e / τ ≤ K → d ≤ (H P e - v e) / τ →
      c * ((v e/H P e - rho)^2 + 1 - w e*H P e/a) ≤ Fast.loss a τ P e := by
  obtain ⟨c,hc,ht⟩ := Fast.loss_quantitative K d hK hd
  refine ⟨c,hc,?_⟩
  intro P a τ hP ha hτ e he hv hd'
  obtain ⟨hw,hv₀,hd₀,hu₀,heq,_,harea⟩ := edge_bounds hP he
  have hh : 0 < H P e := by linarith
  have ha₀ := (disp_pos P).trans_le ha
  unfold Fast.loss
  rw [cost_change hP he hτ]
  refine ht _ _ _ _ _ (div_pos hv₀ hh) ((div_le_one hh).mpr (by linarith))
    (div_le_div_of_nonneg_right (by linarith) hh.le)
    (div_le_div_of_nonneg_right (by linarith) hh.le) ?_
    (div_pos (mul_pos hw hh) ha₀).le ((div_le_one ha₀).mpr (harea.trans ha)) ?_ ?_
  · field_simp
    linarith
  · rw [exp_log (div_pos hh hτ)]
    exact le_trans (le_of_eq (by field_simp)) hv
  · rw [exp_log (div_pos hh hτ)]
    exact hd'.trans_eq (by field_simp)

theorem influence (K d ε : ℝ) (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (P : Finset Pt) (s a : ℝ), Generic P → 0 < s →
      disp P ≤ a → |s^2 * a - gamma| < b → ∀ e ∈ edges P,
      v e / (1/s) ≤ K → d ≤ (H P e - v e) / (1/s) → Fast.loss a (1/s) P e < b →
      |s^2 * w e * v e - 1/√5| < ε := by
  obtain ⟨c,hc,hh⟩ := band_control K d hK hd
  obtain ⟨b,hb,hu⟩ := Fast.product_control ε hε
  refine ⟨min b (c*min b (b^2)), lt_min hb (mul_pos hc (lt_min hb (by positivity))),?_⟩
  intro P s a hP hs ha hnear e he hv hh' hsmall
  obtain ⟨hw,hv₀,hd₀,hu₀,heq,_,harea⟩ := edge_bounds hP he
  have hH : 0 < H P e := by linarith
  have ha₀ := (disp_pos P).trans_le ha
  have hu1 := (div_le_one ha₀).mpr (harea.trans ha)
  have ht := lt_of_mul_lt_mul_left
    (((hh P a _ hP ha (by positivity) e he hv hh').trans_lt hsmall).trans_le (min_le_right _ _)) hc.le
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  have hres := hu _ _ _ (hnear.trans_le (min_le_left _ _)) (div_pos hv₀ hH)
    ((div_le_one hH).mpr (by linarith)) (div_pos (mul_pos hw hH) ha₀).le hu1
    (by rw [abs_lt]; constructor <;> nlinarith only [h₂,hu1,hb])
    (by linarith only [h₁, sq_nonneg (v e/H P e-rho)])
  rwa [show s ^ 2 * a * (w e * H P e / a) * (v e / H P e) =
    s ^ 2 * w e * v e by field_simp] at hres

def Buffered (P : Finset Pt) (z : Pt) (R s d ε : ℝ) : Prop :=
  ∀ e ∈ edges P, distMax e.1 z ≤ R*(1/s) → v e / (1/s) ≤ 2 * R + 1 →
    d ≤ (H P e - v e) / (1/s) → |s^2 * w e * v e - 1/√5| < ε

variable {P : Finset Pt} {z : Pt} {R s d ε : ℝ}

theorem Buffered.gaps (h : Buffered P z R s d ε) (hP : Generic P)
    (hs : 0 < s) (hR : 0 < R) (hd : d ≤ 1) (hd' : d ≤ 1/(10*(2*R+1)))
    (hε : ε ≤ 1/10) : GapLower P z R (1/s) d := by
  intro e he hp _ hv hh
  have hh' : d ≤ (H P e - v e) / (1/s) := by rw [sub_div]; linarith
  have hprod := (h e he hp hv hh').trans_le hε
  rw [one_div, div_inv_eq_mul] at hv ⊢
  exact hd'.trans (gap_control (by linarith) (edge_bounds hP he).1 hs hv hprod)

theorem interior_mono {R' τ : ℝ} (h : LocalInterior z R' τ) (ht : 0 ≤ τ)
    (hR : R ≤ R') : LocalInterior z R τ := by
  have hh := mul_le_mul_of_nonneg_right (add_le_add_left hR 1) ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem buffered_good {L : (Pt → ℝ) → ℝ} {F : Finset (Pt → ℝ)}
    (hP : Generic P) (hs : 0 < s) (hR : 0 < R) (hd : d ≤ 1)
    (hd' : d ≤ 1 / (10 * (2 * (3 * R + 10) + 1)))
    (hdisp : disp P * s^2 < 5/2) (hz : LocalInterior z (3*R+10) (1/s))
    (hx : Buffered P z (3*R+10) s d (min ε (1/10)))
    (hy : Buffered (transpose P) z.swap (3*R+10) s d (min ε (1/10)))
    (hF : ∀ f ∈ F, Test f ∧ Rigid.InCore R f)
    (htest : ∀ f ∈ F, |(∑ p ∈ P, f (zoom s z p)) - L f| < ε) :
    Rigid.Good L R d F ε (crop P s z R) := by
  have hτ : 0 < 1/s := by positivity
  have hR' : 0 < 3*R+10 := by linarith
  have hsep := sep_of_gaps hP hR'.le hτ hz
    (hx.gaps hP hs hR' hd hd' (min_le_right _ _))
    (hy.gaps (transpose_generic hP) hs hR' hd hd' (min_le_right _ _))
  have hz' := interior_mono (R := R) hz hτ.le (by linarith)
  refine crop_good hP hs hR.le hz' hdisp hsep hF ?_ htest
  intro e he hp hq
  have hw := window_bounds hP hR.le hτ hz' hd hsep he hp hq
  exact (hx e he (hp.trans (mul_le_mul_of_nonneg_right (by linarith) hτ.le))
    (hw.1.trans (by linarith)) hw.2).trans_le (min_le_left _ _)

end Golden.Sweep
end
end PartSharpWindow

/- Golden.EnvelopeCenter -/
section PartEnvelopeCenter
/-!
A countable open-box cover can be prefixed with any fixed box.
This turns the area bound in Thick into a finite deletion argument.
-/
noncomputable section
namespace Golden.Pick
open scoped Classical

private def prefixBox (a : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => u n

private theorem remove_box {S T : Set Pt} {c : ℝ} (hS : Thick S c)
    (hc : 0 ≤ c) (l r b t : ℝ) (hlr : l < r) (hbt : b < t)
    (keep : ∀ z ∈ S, (¬ (l < z.1 ∧ z.1 < r ∧ b < z.2 ∧ z.2 < t)) → z ∈ T) :
    Thick T (c - (r-l) * (t-b)) := by
  intro L R B U hrect hcover
  have h0 : ∀ i, prefixBox l L i < prefixBox r R i ∧ prefixBox b B i < prefixBox t U i := by
    rintro (_ | i)
    · exact ⟨hlr, hbt⟩
    · exact hrect i
  have h1 : ∀ z ∈ S, ∃ i, prefixBox l L i < z.1 ∧ z.1 < prefixBox r R i ∧
      prefixBox b B i < z.2 ∧ z.2 < prefixBox t U i := by
    intro z hz
    by_cases h : l < z.1 ∧ z.1 < r ∧ b < z.2 ∧ z.2 < t
    · exact ⟨0, h⟩
    obtain ⟨i, hi⟩ := hcover z (keep z hz h)
    exact ⟨i+1, hi⟩
  obtain ⟨m, hm⟩ := hS _ _ _ _ h0 h1
  cases m with
  | zero => simp at hm; exact (hc.not_gt hm).elim
  | succ m =>
    refine ⟨m, ?_⟩
    rw [Finset.sum_range_succ'] at hm
    simp only [prefixBox] at hm
    exact sub_lt_iff_lt_add.mpr hm

private theorem nonempty {S : Set Pt} {c : ℝ} (hS : Thick S c) (hc : 0 < c) :
    ∃ z, z ∈ S := by
  let g (i : ℕ) := c * ((1:ℝ)/2)^i
  have hg (i : ℕ) : 0 < g i := by unfold g; positivity
  have hd (i : ℕ) : g (i + 1) < g i := by
    rw [show g (i+1) = g i * (1/2) by unfold g; rw [pow_succ]; ring]
    linarith [hg i]
  by_contra hn
  have hn' : ∀ z ∈ S, False := fun z hz => hn ⟨z, hz⟩
  obtain ⟨m, hm⟩ := hS (fun i => g (i+1)) g (fun _ => 0) (fun _ => 1)
    (fun i => ⟨hd i, zero_lt_one⟩) (fun z hz => (hn' z hz).elim)
  simp only [sub_zero, mul_one, Finset.sum_range_sub'] at hm
  have h0 : g 0 = c := by simp [g]
  linarith [hg m]

private theorem remove_points {S : Set Pt} {c r : ℝ} (hS : Thick S c) (hr : 0 < r)
    (B : Finset Pt) (hcost : 16 * B.card * r^2 < c) :
    Thick {z | z ∈ S ∧ ∀ p ∈ B, r < distMax p z} (c - 16 * B.card * r^2) := by
  induction B using Finset.induction_on with
  | empty => simpa using hS
  | @insert p B hp ih =>
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one] at hcost ⊢
    have hB : 16 * B.card * r^2 < c := by nlinarith [sq_nonneg r]
    have h := ih hB
    rw [show c - 16 * ((B.card:ℝ) + 1) * r^2 =
      c - 16 * B.card * r^2 -
        ((p.1 + 2*r) - (p.1 - 2*r)) * ((p.2 + 2*r) - (p.2 - 2*r)) by ring]
    apply remove_box h (sub_nonneg.mpr hB.le) (p.1 - 2*r) (p.1 + 2*r)
      (p.2 - 2*r) (p.2 + 2*r) (by linarith) (by linarith)
    intro z hz hout
    refine ⟨hz.1, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · by_contra! hbad
      obtain ⟨hx,hy⟩ := max_le_iff.mp hbad
      obtain ⟨hx0,hx1⟩ := abs_le.mp hx
      obtain ⟨hy0,hy1⟩ := abs_le.mp hy
      exact hout ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact hz.2 q hq

private theorem trim {S : Set Pt} {c r : ℝ} (hS : Thick S c)
    (hr : 0 < r) (hcost : 36*r < c)
    (hu : ∀ z ∈ S, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) :
    ∃ z ∈ S, r < z.1 ∧ z.1 < 1-r ∧ r < z.2 ∧ z.2 < 1-r := by
  have h₁ : Thick {z | z ∈ S ∧ r < z.1} (c - 9*r) := by
    rw [show 9*r = (2*r - -r)*(2 - -1) by ring]
    apply remove_box hS (by linarith) (-r) (2*r) (-1) 2 (by linarith) (by norm_num)
    intro z hz h
    refine ⟨hz, ?_⟩
    have hu' := hu z hz
    by_contra! hn
    exact h ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h₂ : Thick {z | z ∈ S ∧ r < z.1 ∧ z.1 < 1-r} (c - 18*r) := by
    rw [show c - 18*r = c - 9*r - ((1+r) - (1-2*r))*(2 - -1) by ring]
    apply remove_box h₁ (by linarith) (1-2*r) (1+r) (-1) 2 (by linarith) (by norm_num)
    intro z hz h
    refine ⟨hz.1, hz.2, ?_⟩
    have hu' := hu z hz.1
    by_contra! hn
    exact h ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h₃ : Thick {z | z ∈ S ∧ r < z.1 ∧ z.1 < 1-r ∧ r < z.2} (c - 27*r) := by
    rw [show c - 27*r = c - 18*r - (2 - -1)*(2*r - -r) by ring]
    apply remove_box h₂ (by linarith) (-1) 2 (-r) (2*r) (by norm_num) (by linarith)
    intro z hz h
    refine ⟨hz.1, hz.2.1, hz.2.2, ?_⟩
    have hu' := hu z hz.1
    by_contra! hn
    exact h ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h₄ : Thick {z | z ∈ S ∧ r < z.1 ∧ z.1 < 1-r ∧ r < z.2 ∧ z.2 < 1-r} (c - 36*r) := by
    rw [show c - 36*r = c - 27*r - (2 - -1)*((1+r) - (1-2*r)) by ring]
    apply remove_box h₃ (by linarith) (-1) 2 (1-2*r) (1+r) (by norm_num) (by linarith)
    intro z hz h
    refine ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, ?_⟩
    have hu' := hu z hz.1
    by_contra! hn
    exact h ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact nonempty h₄ (sub_pos.mpr hcost)

theorem center {S : Set Pt} {c r : ℝ} (hS : Thick S c) (_hc : 0 < c)
    (hr : 0 < r) (_hr1 : r ≤ 1) (B : Finset Pt) (hcost : 100*r + 100*B.card*r^2 < c)
    (hu : ∀ z ∈ S, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) :
    ∃ z ∈ S, r < z.1 ∧ z.1 < 1-r ∧ r < z.2 ∧ z.2 < 1-r ∧ ∀ p ∈ B, r < distMax p z := by
  have hn : 0 ≤ (B.card:ℝ) * r^2 := by positivity
  have hc' : 16 * B.card * r^2 < c := by linarith
  have hs' := remove_points hS hr B hc'
  obtain ⟨z, hz, h₁, h₂, h₃, h₄⟩ := trim hs' hr (by linarith) (fun z hz => hu z hz.1)
  exact ⟨z, hz.1, h₁, h₂, h₃, h₄, hz.2⟩

end Golden.Pick
end
end PartEnvelopeCenter

/- Golden.EnvelopeAvoid -/
section PartEnvelopeAvoid
/-!
Discard the left endpoints whose edge losses exceed a threshold.
Use one centre for both coordinate orders, with repeated bad endpoints
paid for at most once.
-/
noncomputable section
open scoped Classical
namespace Golden.Pick
open Golden.Sweep

private def badEdges (g : Finset Pt → Edge → ℝ) (b : ℝ) (P : Finset Pt) : Finset Edge :=
  (edges P).filter (fun e => b ≤ g P e)

private theorem bad_cost {P : Finset Pt} {b : ℝ} {g : Finset Pt → Edge → ℝ}
    (hn : ∀ e ∈ edges P, 0 ≤ g P e) :
    ((badEdges g b P).card : ℝ) * b ≤ ∑ e ∈ edges P, g P e := by
  have hs : badEdges g b P ⊆ edges P := Finset.filter_subset _ _
  calc
    _ = ∑ _e ∈ badEdges g b P, b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ badEdges g b P, g P e := Finset.sum_le_sum fun _ he => (Finset.mem_filter.mp he).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun e he _ => hn e he)

private theorem area_cost {b R s c : ℝ} (hR : 0 < R) (hs : 0 < s) (hb : 0 < b)
    (B : Finset Pt)
    (he : (B.card:ℝ) * b ≤ 2 * ((c*b/(1000*(R+1)^2))*s^2)) :
    100 * B.card * ((R+1)*(1/s))^2 ≤ c/5 := by
  have h : 0 < R + 1 := by linarith
  field_simp at he ⊢
  linarith only [he]

theorem avoid {P : Finset Pt} {S : Set Pt} {c R s b : ℝ} (hS : Thick S c)
    (hc : 0 < c) (hu : ∀ z ∈ S, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)
    (hR : 0 < R) (hs : 0 < s) (hb : 0 < b)
    (hlarge : 1000 * (R+1) < c*s) (hc1 : c ≤ 1)
    (g : Finset Pt → Edge → ℝ)
    (h₀ : ∀ Q ∈ ({P, transpose P} : Finset (Finset Pt)), ∀ e ∈ edges Q, 0 ≤ g Q e)
    (hsum : ∀ Q ∈ ({P, transpose P} : Finset (Finset Pt)),
      (∑ e ∈ edges Q, g Q e) ≤ (c*b/(1000*(R+1)^2))*s^2) :
    ∃ z ∈ S, LocalInterior z R (1/s) ∧
      (∀ e ∈ edges P, distMax e.1 z ≤ R * (1/s) → g P e < b) ∧
      (∀ e ∈ edges (transpose P), distMax e.1 z.swap ≤ R * (1/s) → g (transpose P) e < b) := by
  let X := (badEdges g b P).image Prod.fst
  let Y := (badEdges g b (transpose P)).image (fun e : Edge => e.1.swap)
  let B := X ∪ Y
  have hx : P ∈ ({P, transpose P} : Finset (Finset Pt)) := by simp
  have hy : transpose P ∈ ({P, transpose P} : Finset (Finset Pt)) := by simp
  have h₁ := (bad_cost (b := b) (h₀ _ hx)).trans (hsum _ hx)
  have h₂ := (bad_cost (b := b) (h₀ _ hy)).trans (hsum _ hy)
  have hcard : B.card ≤ (badEdges g b P).card + (badEdges g b (transpose P)).card :=
    (Finset.card_union_le X Y).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hcard' : (B.card:ℝ) ≤ ((badEdges g b P).card:ℝ) + (badEdges g b (transpose P)).card := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hcard
  have hedge := mul_le_mul_of_nonneg_right hcard' hb.le
  have ha := area_cost (c := c) hR hs hb B (by linarith only [h₁, h₂, hedge])
  have hr : 0 < (R+1) * (1/s) := by positivity
  have hthin : 1000 * ((R+1) * (1/s)) < c := by
    field_simp
    linarith only [hlarge]
  have hr1 : (R+1) * (1/s) ≤ 1 := by linarith
  have hcost : 100*((R+1) * (1/s)) + 100*B.card*((R+1)*(1/s))^2 < c := by
    linarith only [ha, hthin, hc]
  obtain ⟨z,hz,hx₀,hx₁,hy₀,hy₁,hout⟩ := center hS hc hr hr1 B hcost hu
  refine ⟨z,hz,⟨hx₀,by linarith,hy₀,by linarith⟩,?_,?_⟩
  · intro e he hd
    by_contra! hbad
    have he' : e.1 ∈ X := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,hbad⟩)
    have hfar := hout e.1 (Finset.mem_union_left Y he')
    linarith only [hd,hfar,show 0 < 1/s by positivity]
  · intro e he hd
    by_contra! hbad
    have he' : e.1.swap ∈ Y := Finset.mem_image_of_mem (fun d : Edge => d.1.swap)
      (Finset.mem_filter.mpr ⟨he,hbad⟩)
    have hfar := hout e.1.swap (Finset.mem_union_right X he')
    have hswap : distMax e.1.swap z = distMax e.1 z.swap := by
      simpa only [Prod.swap_swap] using dist_swap e.1 z.swap
    rw [hswap] at hfar
    linarith only [hd,hfar,show 0 < 1/s by positivity]

end Golden.Pick
end
end PartEnvelopeAvoid

/- Golden.RigidCompact -/
section PartRigidCompact
noncomputable section
open scoped Classical
namespace Golden.Rigid

/-- Precision and finite set of observations for one window. -/
structure Request (R : ℝ) where
  tests : Finset (Pt → ℝ)
  valid : ∀ f ∈ tests, Test f ∧ InCore R f
  error : ℝ
  pos : 0 < error

variable {L : (Pt → ℝ) → ℝ} {R d : ℝ}
instance : Nonempty (Request R) := ⟨⟨∅, by simp, 1, one_pos⟩⟩

def Meets (L : (Pt → ℝ) → ℝ) (d : ℝ) (a : Request R) (Q : Finset Pt) :=
  Good L R d a.tests a.error Q

lemma refinement (a b : Request R) :
    ∃ c : Request R, ∀ L d Q, Meets L d c Q → Meets L d a Q ∧ Meets L d b Q := by
  have valid : ∀ f ∈ a.tests ∪ b.tests, Test f ∧ InCore R f := by
    intro f hf
    exact (Finset.mem_union.mp hf).elim (a.valid f) (b.valid f)
  refine ⟨⟨a.tests ∪ b.tests, valid, min a.error b.error, lt_min a.pos b.pos⟩,?_⟩
  intro L d Q h
  constructor
  · exact ⟨h.bounded,h.sep,h.hit,
      fun p q hp hq hv => lt_of_lt_of_le (h.products p q hp hq hv) (min_le_left _ _),
      fun f hf => lt_of_lt_of_le (h.tests f (Finset.mem_union_left _ hf)) (min_le_left _ _)⟩
  · exact ⟨h.bounded,h.sep,h.hit,
      fun p q hp hq hv => lt_of_lt_of_le (h.products p q hp hq hv) (min_le_right _ _),
      fun f hf => lt_of_lt_of_le (h.tests f (Finset.mem_union_right _ hf)) (min_le_right _ _)⟩

lemma in_box {z : Pt} {A : ℝ} (h : radius z ≤ A) :
    z ∈ Set.Icc (-A,-A) (A,A) := by
  simp only [radius,distMax,sub_zero,max_le_iff,abs_le] at h
  exact ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩

lemma dist_eq_max (p q : Pt) : dist p q = distMax p q := by
  simp only [Prod.dist_eq,Real.dist_eq,distMax]

/-- A compact square has bounded packing number at every fixed separation. -/
lemma card_bound (R : ℝ) (hd : 0 < d) :
    ∃ n : ℕ, ∀ (a : Request R) (Q : Finset Pt), Meets L d a Q → Q.card ≤ n := by
  let A := R+1
  have hcomp : IsCompact (Set.Icc (-A,-A) (A,A)) := isCompact_Icc
  obtain ⟨T,_,hf,hcover⟩ := hcomp.finite_cover_balls (show 0 < d/2 by linarith)
  let := hf.fintype
  refine ⟨Fintype.card T,?_⟩
  intro a Q h
  have near : ∀ p : Q, ∃ z : T, dist p.val z.val < d/2 := by
    intro p
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hcover (in_box (h.bounded p.val p.property)))
    obtain ⟨hT,hball⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z,hT⟩,Metric.mem_ball.mp hball⟩
  choose g hg using near
  have inj : Function.Injective g := by
    intro p q he
    apply Subtype.ext
    by_contra hne
    have hh := h.sep _ p.property _ q.property hne
    rw [← dist_eq_max] at hh
    have hp := hg p
    rw [he] at hp
    have hq := hg q
    rw [dist_comm] at hq
    linarith [_root_.dist_triangle p.val (g q).val q.val]
  simpa using Fintype.card_le_of_injective g inj

lemma fixed_card (hd : 0 < d) (h : ∀ a : Request R, ∃ Q, Meets L d a Q) :
    ∃ n : ℕ, ∀ a : Request R, ∃ Q : Finset Pt, Q.card = n ∧ Meets L d a Q := by
  obtain ⟨K,hK⟩ := card_bound (L:=L) R hd
  let T := fun a : Request R => {n : ℕ | ∃ Q : Finset Pt, Q.card = n ∧ Meets L d a Q}
  have hdir : Directed (· ⊇ ·) T := by
    intro a b
    obtain ⟨c,hc⟩ := refinement a b
    refine ⟨c,?_,?_⟩
    · rintro n ⟨Q,hn,hQ⟩
      exact ⟨Q,hn,(hc L d Q hQ).1⟩
    · rintro n ⟨Q,hn,hQ⟩
      exact ⟨Q,hn,(hc L d Q hQ).2⟩
  have hne (a : Request R) : (T a).Nonempty := by
    obtain ⟨Q,hQ⟩ := h a
    exact ⟨Q.card,Q,rfl,hQ⟩
  have hfin (a : Request R) : (T a).Finite := by
    apply (Set.finite_Iic K).subset
    rintro n ⟨Q,rfl,hQ⟩
    exact hK a Q hQ
  obtain ⟨n,hn⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hdir hne (fun a => (hfin a).isCompact) (fun a => (hfin a).isClosed)
  exact ⟨n,Set.mem_iInter.mp hn⟩

variable {n : ℕ}

def points (x : Fin n → Pt) : Finset Pt := Finset.univ.image x

@[simp] lemma mem_points {x : Fin n → Pt} {z : Pt} :
    z ∈ points x ↔ ∃ i, x i = z := by
  simp [points]

lemma apply_mem_points (x : Fin n → Pt) (i : Fin n) : x i ∈ points x :=
  mem_points.mpr ⟨i,rfl⟩

def drawings (L : (Pt → ℝ) → ℝ) (d : ℝ) (n : ℕ) (a : Request R) :
    Set (Fin n → Pt) := {x | Function.Injective x ∧ Meets L d a (points x)}

lemma enumerate (Q : Finset Pt) (hn : Q.card = n) : ∃ x : Fin n → Pt,
    Function.Injective x ∧ Q = points x := by
  let e := (Finset.equivFinOfCardEq hn).symm
  let x : Fin n → Pt := fun i => (e i).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  refine ⟨x,hx,Finset.ext ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    exact mem_points.mpr ⟨i,congrArg Subtype.val hi⟩
  · intro hz
    obtain ⟨i,rfl⟩ := mem_points.mp hz
    exact (e i).property

lemma extract (hd : 0 < d) (h : ∀ a : Request R, ∃ Q, Meets L d a Q) :
    ∃ n : ℕ, ∃ x : Fin n → Pt, ∀ a : Request R, x ∈ closure (drawings L d n a) := by
  obtain ⟨n,hn⟩ := fixed_card hd h
  let S := fun a : Request R => closure (drawings L d n a)
  have hdir : Directed (· ⊇ ·) S := by
    intro a b
    obtain ⟨c,hc⟩ := refinement a b
    refine ⟨c,closure_mono ?_,closure_mono ?_⟩
    · exact fun x hx => ⟨hx.1,(hc L d (points x) hx.2).1⟩
    · exact fun x hx => ⟨hx.1,(hc L d (points x) hx.2).2⟩
  have hne (a : Request R) : (S a).Nonempty := by
    obtain ⟨Q,hQ,hq⟩ := hn a
    obtain ⟨x,hx,rfl⟩ := enumerate Q hQ
    exact ⟨x,subset_closure (show x ∈ drawings L d n a from ⟨hx,hq⟩)⟩
  have compact (a : Request R) : IsCompact (S a) := by
    let A := R + 1
    let low : Fin n → Pt := fun _ => (-A,-A)
    let high : Fin n → Pt := fun _ => (A,A)
    have box : IsCompact (Set.Icc low high) := isCompact_Icc
    apply box.of_isClosed_subset isClosed_closure
    apply closure_minimal _ box.isClosed
    intro x hx
    have hi (i : Fin n) := in_box (hx.2.bounded (x i) (apply_mem_points x i))
    exact ⟨fun i => (hi i).1,fun i => (hi i).2⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hne compact (fun _ => isClosed_closure)
  exact ⟨n,x,Set.mem_iInter.mp hx⟩

end Golden.Rigid
end
end PartRigidCompact

/- Golden.RigidCompactLimit -/
section PartRigidCompactLimit
noncomputable section
open scoped Classical
namespace Golden.Rigid

variable {L : (Pt → ℝ) → ℝ} {R d : ℝ} {n : ℕ} {x : Fin n → Pt}

def AtLimit (L : (Pt → ℝ) → ℝ) (R d : ℝ) (x : Fin n → Pt) :=
  ∀ a : Request R, x ∈ closure (drawings L d n a)

lemma AtLimit.closed (h : AtLimit L R d x) (a : Request R) {p : (Fin n → Pt) → Prop}
    (hc : IsClosed {y | p y}) (hp : ∀ y ∈ drawings L d n a, p y) : p x :=
  closure_minimal (show drawings L d n a ⊆ {y | p y} from hp) hc (h a)

lemma AtLimit.injective (h : AtLimit L R d x) (hd : 0 < d) : Function.Injective x := by
  intro i j he
  by_contra hn
  let a : Request R := ⟨∅, by simp, 1, one_pos⟩
  have hg : d ≤ distMax (x i) (x j) := by
    apply h.closed a (p := fun y => d ≤ distMax (y i) (y j))
    · exact isClosed_le continuous_const (by unfold distMax; fun_prop)
    · intro y hy
      exact hy.2.sep _ (apply_mem_points y i) _ (apply_mem_points y j) (hy.1.ne hn)
  simp [he,distMax] at hg
  exact hd.not_ge hg

lemma test_cont {f : Pt → ℝ} (hf : Test f) : Continuous f := by
  rw [Metric.continuous_iff]
  intro z ε he
  obtain ⟨δ,hd,hu⟩ := hf.1 z ε he
  refine ⟨δ,hd,?_⟩
  intro w hw
  rw [dist_comm,dist_eq_max] at hw
  rw [dist_comm,Real.dist_eq]
  exact hu w hw

lemma sum_on_points {y : Fin n → Pt} (hy : Function.Injective y) (f : Pt → ℝ) :
    (∑ z ∈ points y, f z) = ∑ i, f (y i) :=
  Finset.sum_image hy.injOn

lemma AtLimit.tests (h : AtLimit L R d x) (hd : 0 < d)
    (f : Pt → ℝ) (hf : Test f) (hc : InCore R f) :
    L f = ∑ z ∈ points x, f z := by
  rw [sum_on_points (h.injective hd)]
  symm
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let a : Request R := ⟨{f}, by simpa using And.intro hf hc, ε, hε⟩
  apply h.closed a (p := fun y => |(∑ i, f (y i)) - L f| ≤ ε)
  · have hs : Continuous (fun y : Fin n → Pt => ∑ i, f (y i)) :=
      continuous_finsetSum _ (fun i _ => (test_cont hf).comp (continuous_apply i))
    exact isClosed_le (hs.sub continuous_const).abs continuous_const
  · intro y hy
    rw [← sum_on_points hy.1]
    exact (hy.2.tests f (Finset.mem_singleton_self f)).le

private lemma shrink {l r b t : ℝ} (hl : l < r) (hb : b < t)
    (ha : 3 < (r-l)*(t-b)) :
    ∃ η : ℝ, 0 < η ∧ l+η < r-η ∧ b+η < t-η ∧
      5/2 < (r-η-(l+η))*(t-η-(b+η)) := by
  let y := (r-l)+(t-b)
  have hy : 0 < y := add_pos (sub_pos.mpr hl) (sub_pos.mpr hb)
  let η := (1/8 : ℝ) / y
  have hη : 0 < η := div_pos (by norm_num) hy
  have he : η * ((r-l)+(t-b)) = 1/8 := div_mul_cancel₀ _ hy.ne'
  refine ⟨η,hη,?_,?_,?_⟩
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h (sub_pos.mpr hb).le,
      mul_pos hη (sub_pos.mpr hl)]
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h (sub_pos.mpr hl).le,
      mul_pos hη (sub_pos.mpr hb)]
  · nlinarith [sq_nonneg η]

lemma AtLimit.hit (h : AtLimit L R d x)
    (l r b t : ℝ) (hl : -R < l) (hr : r < R) (hb : -R < b) (ht : t < R)
    (hw : l < r) (hh : b < t) (ha : 3 < (r-l)*(t-b)) :
    ∃ z ∈ points x, l < z.1 ∧ z.1 < r ∧ b < z.2 ∧ z.2 < t := by
  obtain ⟨η,hη,hw',hh',ha'⟩ := shrink hw hh ha
  let a : Request R := ⟨∅,by simp,1,one_pos⟩
  let prop := fun y : Fin n → Pt => ∃ i, l+η ≤ (y i).1 ∧ (y i).1 ≤ r-η ∧
    b+η ≤ (y i).2 ∧ (y i).2 ≤ t-η
  have hi : prop x := by
    apply h.closed a (p := prop)
    · unfold prop
      rw [Set.ofPred_exists]
      apply isClosed_iUnion_of_finite
      intro i
      simp only [Set.ofPred_and]
      exact (isClosed_le continuous_const (continuous_apply i).fst).inter
        ((isClosed_le (continuous_apply i).fst continuous_const).inter
          ((isClosed_le continuous_const (continuous_apply i).snd).inter
            (isClosed_le (continuous_apply i).snd continuous_const)))
    · intro y hy
      obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := hy.2.hit _ _ _ _ (by linarith) (by linarith)
        (by linarith) (by linarith) hw' hh' ha'
      obtain ⟨i,rfl⟩ := mem_points.mp hz
      exact ⟨i,h₁.le,h₂.le,h₃.le,h₄.le⟩
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := hi
  exact ⟨x i,apply_mem_points x i,by linarith,by linarith,by linarith,by linarith⟩

/-- Closed alternative for a labelled pair. A blocker may move onto the
boundary of the box, which is why the visibility test must use the closed box. -/
def alternative (R ε : ℝ) (i j : Fin n) (y : Fin n → Pt) : Prop :=
  R ≤ radius (y i) ∨ R ≤ radius (y j) ∨
  abs (|((y j).1-(y i).1)*((y j).2-(y i).2)| - 1 / Real.sqrt 5) ≤ ε ∨
  ∃ k, k ≠ i ∧ k ≠ j ∧ side (y i).1 (y j).1 (y k).1 ∧
    side (y i).2 (y j).2 (y k).2

lemma closed_side {f g k : (Fin n → Pt) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    IsClosed {y | side (f y) (g y) (k y)} := by
  simp only [side_iff,Set.ofPred_and]
  exact (isClosed_le (hf.min hg) hk).inter (isClosed_le hk (hf.max hg))

lemma alternative_closed (R ε : ℝ) (i j : Fin n) :
    IsClosed {y | alternative R ε i j y} := by
  unfold alternative
  simp only [Set.ofPred_or]
  refine IsClosed.union ?_ (IsClosed.union ?_ (IsClosed.union ?_ ?_))
  · exact isClosed_le continuous_const (by unfold radius distMax; fun_prop)
  · exact isClosed_le continuous_const (by unfold radius distMax; fun_prop)
  · exact isClosed_le (by fun_prop) continuous_const
  · rw [Set.ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro k
    simp only [Set.ofPred_and]
    exact isClosed_const.inter (isClosed_const.inter
      ((closed_side (continuous_apply i).fst (continuous_apply j).fst
        (continuous_apply k).fst).inter
          (closed_side (continuous_apply i).snd (continuous_apply j).snd
            (continuous_apply k).snd)))

lemma alternative_finite {a : Request R} {y : Fin n → Pt}
    (hy : y ∈ drawings L d n a) {i j : Fin n} (hij : i ≠ j) :
    alternative R a.error i j y := by
  rcases le_or_gt R (radius (y i)) with hi|hi
  · exact Or.inl hi
  right
  rcases le_or_gt R (radius (y j)) with hj|hj
  · exact Or.inl hj
  right
  by_cases hv : Visible (↑(points y)) (y i) (y j)
  · exact Or.inl (hy.2.products _ _ hi hj hv).le
  right
  by_contra hn
  apply hv
  refine ⟨apply_mem_points y i,apply_mem_points y j,hy.1.ne hij,?_⟩
  intro z hz hx hz'
  obtain ⟨k,rfl⟩ := mem_points.mp hz
  by_cases hki : k = i
  · exact Or.inl (congrArg y hki)
  by_cases hkj : k = j
  · exact Or.inr (congrArg y hkj)
  exact (hn ⟨k,hki,hkj,hx,hz'⟩).elim

lemma AtLimit.products (h : AtLimit L R d x) (hd : 0 < d) (p q : Pt)
    (hp : radius p < R) (hq : radius q < R) (hv : Visible (↑(points x)) p q) :
    |(q.1-p.1)*(q.2-p.2)| = 1 / Real.sqrt 5 := by
  obtain ⟨i,rfl⟩ := mem_points.mp hv.1
  obtain ⟨j,rfl⟩ := mem_points.mp hv.2.1
  have hij : i ≠ j := fun he => hv.2.2.1 (congrArg x he)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let a : Request R := ⟨∅,by simp,ε,hε⟩
  have ha : alternative R ε i j x :=
    h.closed a (p := alternative R ε i j) (alternative_closed R ε i j)
      (fun _ hy => alternative_finite hy hij)
  rcases ha with hi | hj | hc | ⟨k,hki,hkj,h₁,h₂⟩
  · exact (hp.not_ge hi).elim
  · exact (hq.not_ge hj).elim
  · exact hc
  · rcases hv.2.2.2 _ (apply_mem_points x k) h₁ h₂ with he|he
    · exact (hki (h.injective hd he)).elim
    · exact (hkj (h.injective hd he)).elim

theorem Approximable.windows (h : Approximable L) : Windows L := by
  intro r hr
  obtain ⟨δ,hδ,hgood⟩ := h r hr
  obtain ⟨m,y,hy⟩ := extract (L:=L) (R:=r) hδ
    (fun a => hgood a.tests a.valid a.error a.pos)
  have hlim : AtLimit L r δ y := hy
  exact ⟨points y, hlim.tests hδ, hlim.hit, hlim.products hδ⟩

theorem Approximable.golden (h : Approximable L) : GoldenLawSupport L :=
  h.windows.golden

end Golden.Rigid
end
end PartRigidCompactLimit

/- Golden.RigidFinish -/
section PartRigidFinish
noncomputable section
namespace Golden.Rigid

/-- Uniform finite-window input. The separation scale d is fixed before the
mass, tolerance, configuration, target functional and observation family. -/
def Transfer : Prop :=
  ∀ R : ℝ, 0 < R → ∃ d : ℝ, 0 < d ∧
    ∀ c ε : ℝ, 0 < c → c ≤ 1 → 0 < ε →
    ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℕ, ∀ P : Finset Pt, InSquare P → N₀ ≤ P.card →
      |(P.card : ℝ) * disp P - gamma| < b →
      ∀ L : (Pt → ℝ) → ℝ, ∀ F : Finset (Pt → ℝ),
        (∀ f ∈ F, Test f ∧ InCore R f) →
        Thick {z | (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) ∧
          ∀ f ∈ F, |sample P z f - L f| < ε / 2} c →
        ∃ Q : Finset Pt, Good L R d F ε Q

lemma thick_lower {S : Set Pt} {c c' : ℝ} (h : Thick S c) (hc : c' ≤ c) :
    Thick S c' := by
  intro l r b t hr hs
  obtain ⟨m,hm⟩ := h l r b t hr hs
  exact ⟨m,hc.trans_lt hm⟩

theorem Transfer.localClaim (h : Transfer) : LocalClaim := by
  intro P hP hN hconverges L hL
  apply Approximable.golden
  intro R hR
  obtain ⟨d,hd,transfer⟩ := h R hR
  refine ⟨d,hd,?_⟩
  intro F hF ε hε
  obtain ⟨c,hc,frequent⟩ := hL F (fun f hf => (hF f hf).1) (ε/2) (half_pos hε)
  obtain ⟨b,hb,N₀,finite⟩ := transfer (min c 1) ε (lt_min hc one_pos)
    (min_le_right _ _) hε
  obtain ⟨j₁,h₁⟩ := hN N₀
  obtain ⟨j₂,h₂⟩ := hconverges b hb
  obtain ⟨j,hj,thick⟩ := frequent (max j₁ j₂)
  exact finite (P j) (hP j) (h₁ j ((le_max_left _ _).trans hj))
    (h₂ j ((le_max_right _ _).trans hj)) L F hF (thick_lower thick (min_le_left _ _))

end Golden.Rigid
end
end PartRigidFinish

/- Golden.EnvelopePerturb -/
section PartEnvelopePerturb
/-!
Small generic perturbations preserve sample values for any fixed finite
family of tests. One displacement bound works simultaneously at all centres.
-/
noncomputable section
open scoped Classical
namespace Golden.Pick

theorem distMax_eq_dist (p q : Pt) : distMax p q = dist p q := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rfl

theorem continuous_test {f : Pt → ℝ} (hf : Test f) : Continuous f := by
  apply Metric.continuous_iff.mpr
  intro p ε hε
  obtain ⟨d, hd, h⟩ := hf.1 p ε hε
  refine ⟨d, hd, ?_⟩
  intro q hq
  rw [dist_comm, Real.dist_eq]
  apply h
  rwa [distMax_eq_dist, dist_comm]

theorem uniform_test {f : Pt → ℝ} (hf : Test f) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ p q : Pt, distMax p q < d → |f p - f q| < η := by
  obtain ⟨R, _, hR⟩ := hf.2
  let o : Pt := (0,0)
  have hu := (isCompact_closedBall o (R+1)).uniformContinuousOn_of_continuous
    (continuous_test hf).continuousOn
  obtain ⟨d, hd, hh⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  refine ⟨min 1 d, lt_min zero_lt_one hd, ?_⟩
  intro p q hpq
  rw [distMax_eq_dist] at hpq
  obtain ⟨hpq1,hpqd⟩ := lt_min_iff.mp hpq
  have outside (x y : Pt) (hx : R+1 < dist x o) (hy : dist x y < 1) :
      f x = 0 ∧ f y = 0 := by
    have hy' := dist_triangle x y o
    constructor
    · exact hR x (by rw [distMax_eq_dist]; change R < dist x o; linarith)
    · exact hR y (by rw [distMax_eq_dist]; change R < dist y o; linarith)
  rcases le_or_gt (dist p o) (R+1) with hp | hp
  · rcases le_or_gt (dist q o) (R+1) with hq | hq
    · rw [← Real.dist_eq]
      exact hh p (Metric.mem_closedBall.mpr hp) q (Metric.mem_closedBall.mpr hq) hpqd
    · obtain ⟨hfq, hfp⟩ := outside q p hq (by rwa [dist_comm])
      simpa only [hfp, hfq, sub_self, abs_zero] using hη
  · obtain ⟨hfp,hfq⟩ := outside p q hp hpq1
    simpa only [hfp, hfq, sub_self, abs_zero] using hη

theorem common_modulus (F : Finset (Pt → ℝ)) (hF : ∀ f ∈ F, Test f)
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ f ∈ F, ∀ p q : Pt, distMax p q < d → |f p - f q| < η := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert f F _ ih =>
    obtain ⟨u,hu,ha⟩ := uniform_test (hF f (Finset.mem_insert_self _ _)) hη
    obtain ⟨v,hv,hb⟩ := ih (fun g hg => hF g (Finset.mem_insert_of_mem hg))
    refine ⟨min u v, lt_min hu hv, ?_⟩
    intro g hg p q hd
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ha p q (lt_min_iff.mp hd).1
    · exact hb g hg p q (lt_min_iff.mp hd).2

private def zoom (s : ℝ) (z p : Pt) : Pt := (s*(p.1-z.1), s*(p.2-z.2))

private theorem zoom_dist {s : ℝ} (hs : 0 ≤ s) (z p q : Pt) :
    distMax (zoom s z p) (zoom s z q) = s * distMax p q := by
  simp only [distMax, zoom, ← mul_sub, sub_sub_sub_cancel_right,
    abs_mul, abs_of_nonneg hs, mul_max_of_nonneg _ _ hs]

theorem perturb_abs {P : Finset Pt} (hP : InSquare P) (F : Finset (Pt → ℝ))
    (hF : ∀ f ∈ F, Test f) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Finset Pt, Generic Q ∧ Q.card = P.card ∧ |disp Q - disp P| ≤ ε ∧
      ∀ z : Pt, ∀ f ∈ F, |sample Q z f - sample P z f| < ε := by
  let n := (P.card : ℝ)
  let s := Real.sqrt n
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hn' : 0 < n+1 := by linarith
  have hs' : 0 < s+1 := by linarith
  let η := ε / (n+1)
  have hη : 0 < η := div_pos hε hn'
  obtain ⟨d, hd, hfine⟩ := common_modulus F hF hη
  let u := min ε (d / (s+1))
  have hu : 0 < u := lt_min hε (div_pos hd hs')
  obtain ⟨g, hgeneric, hinj, hnear, hdisp⟩ := generic_image hP hu
  have hcard := Finset.card_image_of_injOn hinj
  have huε : u ≤ ε := min_le_left _ _
  have hud : u * (s+1) ≤ d := (le_div_iff₀ hs').mp (min_le_right _ _)
  have hback : disp P ≤ disp (P.image g) + 4 * (u / 4) := by
    apply disp_transfer (by linarith)
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    refine ⟨p,hp,?_⟩
    rw [distMax_eq_dist, dist_comm, ← distMax_eq_dist]
    exact hnear p hp
  refine ⟨P.image g, hgeneric, hcard, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  intro z f hf
  have hpoint (p : Pt) (hp : p ∈ P) :
      |f (zoom s z p) - f (zoom s z (g p))| ≤ η := by
    refine (hfine f hf _ _ ?_).le
    rw [zoom_dist hs]
    have hlt : distMax p (g p) ≤ u := by linarith [hnear p hp]
    linarith [mul_le_mul_of_nonneg_left hlt hs]
  rw [abs_sub_comm, sample, sample, hcard, Finset.sum_image hinj, ← Finset.sum_sub_distrib]
  change |∑ p ∈ P, (f (zoom s z p) - f (zoom s z (g p)))| < ε
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum hpoint) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  change n * η < ε
  have htotal : η * (n+1) = ε := div_mul_cancel₀ ε hn'.ne'
  linarith

theorem perturb {P : Finset Pt} (hP : InSquare P) (F : Finset (Pt → ℝ))
    (hF : ∀ f ∈ F, Test f) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Finset Pt, Generic Q ∧ Q.card = P.card ∧ disp Q ≤ disp P + ε ∧
      ∀ z : Pt, ∀ f ∈ F, |sample Q z f - sample P z f| < ε := by
  obtain ⟨Q,hQ,hcard,hdisp,hsample⟩ := perturb_abs hP F hF hε
  exact ⟨Q,hQ,hcard,by linarith [(abs_le.mp hdisp).2], hsample⟩

end Golden.Pick
end
end PartEnvelopePerturb

/- Golden.SweepTransfer -/
section PartSweepTransfer
noncomputable section
namespace Golden
open Rigid

/-- The generic version allows an extra quarter of the test tolerance
inside the thick event. The output tolerance is unchanged. -/
def GenericTransfer : Prop :=
  ∀ R : ℝ, 0 < R → ∃ d : ℝ, 0 < d ∧
    ∀ c ε : ℝ, 0 < c → c ≤ 1 → 0 < ε →
    ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℕ, ∀ P : Finset Pt, Generic P → N₀ ≤ P.card →
      |(P.card : ℝ) * disp P - gamma| < b →
      ∀ L : (Pt → ℝ) → ℝ, ∀ F : Finset (Pt → ℝ),
        (∀ f ∈ F, Test f ∧ InCore R f) →
        Thick {z | (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) ∧
          ∀ f ∈ F, |sample P z f - L f| < 3 * ε / 4} c →
        ∃ Q : Finset Pt, Good L R d F ε Q

theorem GenericTransfer.transfer (h : GenericTransfer) : Rigid.Transfer := by
  intro R hR
  obtain ⟨d,hd,h⟩ := h R hR
  refine ⟨d,hd,?_⟩
  intro c ε hc hc₁ hε
  obtain ⟨b,hb,N₀,h⟩ := h c ε hc hc₁ hε
  refine ⟨b/2,half_pos hb,N₀,?_⟩
  intro P hP hN hdisp L F hF hthick
  let n : ℝ := P.card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn₁ : 0 < n + 1 := by linarith
  let τ := min (ε/4) ((b/2)/(n+1))
  have hτ : 0 < τ := lt_min (by linarith) (div_pos (half_pos hb) hn₁)
  have hτε : τ ≤ ε/4 := min_le_left _ _
  have hτn : τ * (n + 1) ≤ b/2 := (le_div_iff₀ hn₁).mp (min_le_right _ _)
  obtain ⟨Q,hQ,hcard,harea,hsample⟩ :=
    Pick.perturb_abs hP F (fun f hf => (hF f hf).1) hτ
  have hdQ : |(Q.card : ℝ) * disp Q - gamma| < b := by
    rw [hcard]
    have hw : |n * disp Q - n * disp P| ≤ n * τ := by
      rw [← mul_sub,abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left harea hn
    change |n * disp P - gamma| < b/2 at hdisp
    exact (abs_sub_le (n * disp Q) (n * disp P) gamma).trans_lt
      (by linarith only [hdisp,hτn,hτ,hw])
  apply h Q hQ (by rwa [hcard]) hdQ L F hF
  intro l r y t hrect hcover
  apply hthick l r y t hrect
  rintro z ⟨hz,htest⟩
  apply hcover z
  refine ⟨hz,?_⟩
  intro f hf
  exact (abs_sub_le (sample Q z f) (sample P z f) (L f)).trans_lt
    (by linarith only [htest f hf,hsample z f hf,hτε])

theorem GenericTransfer.localClaim (h : GenericTransfer) : LocalClaim :=
  h.transfer.localClaim

end Golden
end
end PartSweepTransfer

/- Golden.SharpLocal -/
section PartSharpLocal
noncomputable section
open Real
namespace Golden.Sweep

private theorem both_axes {P Q : Finset Pt} (hP : Generic P)
    (hQ : Q ∈ ({P, transpose P} : Finset (Finset Pt))) :
    Generic Q ∧ Q.card = P.card ∧ disp Q = disp P := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl
  · exact ⟨hP,rfl,rfl⟩
  · exact ⟨transpose_generic hP, transpose_card P, transpose_disp P⟩

theorem typical (R d c ε : ℝ) (hR : 0 < R) (hd : 0 < d) (hc : 0 < c)
    (hc₁ : c ≤ 1) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℕ, ∀ P : Finset Pt, Generic P → N₀ ≤ P.card →
    |(P.card:ℝ) * disp P - gamma| < b → 0 < √P.card ∧ disp P * (√P.card)^2 < 5/2 ∧
      ∀ S : Set Pt, Thick S c → (∀ z ∈ S, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) →
        ∃ z ∈ S, LocalInterior z R (1/√P.card) ∧ Buffered P z R (√P.card) d ε ∧
          Buffered (transpose P) z.swap R (√P.card) d ε := by
  obtain ⟨b,hb,hprod⟩ := influence (2*R+1) d ε (by linarith) hd hε
  obtain ⟨c',hc',N₀,hN⟩ := Fast.uniform_totals (c*b/(1000*(R+1)^2)) (1000*(R+1)/c)
    (by positivity) (by positivity)
  refine ⟨min (min c' b) (1/2), lt_min (lt_min hc' hb) (by norm_num), N₀, ?_⟩
  intro P hP hcard hnear
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := And.intro (lt_min_iff.mp (lt_min_iff.mp hnear).1)
    (lt_min_iff.mp hnear).2
  obtain ⟨hM,hsum⟩ := hN P.card hcard
  have hs : 0 < √P.card := lt_trans (by positivity) hM
  have hsq : (√P.card)^2 = (P.card:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have hdisp : disp P * (√P.card)^2 < 5/2 := by
    rw [hsq,mul_comm]
    linarith [(abs_lt.mp h₃).2, gamma_bounds.2]
  refine ⟨hs, hdisp, ?_⟩
  intro S hS hu
  have hl := (div_lt_iff₀' hc).mp hM
  let g := Fast.loss (disp P) (1 / √P.card)
  have h₀ : ∀ Q ∈ ({P, transpose P} : Finset (Finset Pt)), ∀ e ∈ edges Q, 0 ≤ g Q e := by
    intro Q hQ e he
    obtain ⟨hgen,_,hdQ⟩ := both_axes hP hQ
    exact Fast.loss_nonneg hgen hdQ.le (by positivity) he
  have ht : ∀ Q ∈ ({P, transpose P} : Finset (Finset Pt)),
      (∑ e ∈ edges Q, g Q e) ≤ c*b/(1000*(R+1)^2)*(√P.card)^2 := by
    intro Q hQ
    obtain ⟨hgen,hcQ,hdQ⟩ := both_axes hP hQ
    rw [hsq]
    exact hsum Q _ hgen hcQ hdQ.le h₁
  obtain ⟨z,hz,hint,hx,hy⟩ := Pick.avoid hS hc hu hR hs hb hl hc₁ g h₀ ht
  have hm : |(√P.card)^2 * disp P - gamma| < b := by rwa [hsq]
  refine ⟨z,hz,hint,?_,?_⟩
  · intro e he hp hv hh
    exact hprod P _ _ hP hs le_rfl hm e he hv hh (hx e he hp)
  · intro e he hp hv hh
    exact hprod (transpose P) _ _ (transpose_generic hP) hs (transpose_disp P).le hm
      e he hv hh (hy e he hp)

end Golden.Sweep

namespace Golden
open Sweep

theorem genericTransfer : GenericTransfer := by
  intro R hR
  let d := 1 / (10 * (2 * (3 * R + 10) + 1))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨d,hd,?_⟩
  intro c ε hc hc₁ hε
  obtain ⟨b,hb,N₀,h⟩ := typical (3*R+10) d c (min ε (1/10))
    (by linarith) hd hc hc₁ (lt_min hε (by norm_num))
  refine ⟨b,hb,N₀,?_⟩
  intro P hP hN hnear L F hF hthick
  obtain ⟨hs,hdisp,hcenter⟩ := h P hP hN hnear
  obtain ⟨z,hz,hint,hx,hy⟩ := hcenter _ hthick (fun _ h => h.1)
  refine ⟨crop P (√P.card) z R,
    buffered_good hP hs hR hd' le_rfl hdisp hint hx hy hF ?_⟩
  intro f hf
  exact (hz.2 f hf).trans (by linarith)

theorem local_classification : LocalClaim := genericTransfer.localClaim

end Golden
end
end PartSharpLocal

/- Golden.RigidProbability -/
section PartRigidProbability
/-!
Probability bridge. The uniform centre has planar volume restricted to
the unit square. Finite simultaneous test vectors take values in a real
space with sup distance. Their weak convergence is expressed via bounded
continuous [0,1]-valued observables.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Topology
namespace Golden.Rigid

def square : Set Pt := Set.Icc (0,0) (1,1)

lemma square_mem (z : Pt) : z ∈ square ↔
    0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
  exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1,h.2.2.1⟩,⟨h.2.1,h.2.2.2⟩⟩⟩

lemma square_volume : volume square = 1 := by
  have he : square = (Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1) := by
    ext z
    exact square_mem z |>.trans
      ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  norm_num

theorem thick_of_volume {S : Set Pt} {c : ℝ}
    (h : ENNReal.ofReal c < volume S) : Thick S c := by
  intro l r b t hpos hcover
  let U (i : ℕ) := Set.Ioo (l i) (r i) ×ˢ Set.Ioo (b i) (t i)
  have hs : S ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i,h₁,h₂,h₃,h₄⟩ := hcover z hz
    exact Set.mem_iUnion.mpr ⟨i,⟨h₁,h₂⟩,h₃,h₄⟩
  have hv (i : ℕ) : volume (U i) =
      ENNReal.ofReal ((r i - l i)*(t i - b i)) := by
    unfold U
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,
      ENNReal.ofReal_mul (sub_nonneg.mpr (hpos i).1.le)]
  by_contra! hn
  apply h.not_ge
  refine (measure_mono hs).trans ((measure_iUnion_le U).trans ?_)
  apply ENNReal.tsum_le_of_sum_range_le
  intro m
  simp_rw [hv]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hpos i).1.le) (sub_nonneg.mpr (hpos i).2.le))]
  exact ENNReal.ofReal_le_ofReal (hn m)

def TestVector (F : Finset (Pt → ℝ)) (M : (Pt → ℝ) → ℝ) : (↥F → ℝ) :=
  fun i => M i.val

lemma vector_lt {F : Finset (Pt → ℝ)} {M L : (Pt → ℝ) → ℝ} {ε : ℝ} (hε : 0 < ε) :
    dist (TestVector F M) (TestVector F L) < ε ↔ ∀ f ∈ F, |M f - L f| < ε := by
  rw [dist_pi_lt_iff hε]
  simp only [Real.dist_eq,TestVector]
  exact ⟨fun h f hf => h ⟨f,hf⟩,fun h i => h _ i.property⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def FiniteWeak (P : ℕ → Finset Pt) (μ : Measure Ω) (X : Ω → (Pt → ℝ) → ℝ) : Prop :=
  ∀ F : Finset (Pt → ℝ), (∀ f ∈ F, Test f) →
  ∀ g : (↥F → ℝ) → ℝ, Continuous g → (∀ v, 0 ≤ g v ∧ g v ≤ 1) →
    Tendsto (fun j => ∫⁻ z in square,
        ENNReal.ofReal (g (TestVector F (sample (P j) z)))) atTop
      (𝓝 (∫⁻ w, ENNReal.ofReal (g (TestVector F (X w))) ∂μ))

def TestSupport (μ : Measure Ω) (X : Ω → (Pt → ℝ) → ℝ) (L : (Pt → ℝ) → ℝ) : Prop :=
  ∀ F : Finset (Pt → ℝ), (∀ f ∈ F, Test f) → ∀ ε : ℝ, 0 < ε →
    0 < μ {w | ∀ f ∈ F, |X w f - L f| < ε}

variable {P : ℕ → Finset Pt} {μ : Measure Ω} {X : Ω → (Pt → ℝ) → ℝ}
  {L : (Pt → ℝ) → ℝ}

/-- The lower bound at a support point is obtained from a single continuous
tent in the finite-dimensional observation space. -/
theorem FiniteWeak.localSupport (hw : FiniteWeak P μ X)
    (hX : ∀ f : Pt → ℝ, Test f → Measurable fun w => X w f)
    (hs : TestSupport μ X L) : LocalSupport P L := by
  intro F hF ε hε
  let g := fun v : (↥F → ℝ) => min 1 (max 0 (ε - dist v (TestVector F L)))
  have hg : Continuous g := by unfold g; fun_prop
  have hb (v : ↥F → ℝ) : 0 ≤ g v ∧ g v ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have gm : Measurable (fun w => ENNReal.ofReal (g (TestVector F (X w)))) := by
    have hm : Measurable (fun w => TestVector F (X w)) :=
      measurable_pi_iff.mpr (fun i => hX i.val (hF i.val i.property))
    exact (hg.measurable.comp hm).ennreal_ofReal
  have pos : 0 < ∫⁻ w, ENNReal.ofReal (g (TestVector F (X w))) ∂μ := by
    apply (lintegral_pos_iff_support gm).mpr
    refine lt_of_lt_of_le (hs F hF ε hε) (measure_mono ?_)
    intro w hw'
    have hd : dist (TestVector F (X w)) (TestVector F L) < ε :=
      (vector_lt hε).mpr hw'
    have hp : 0 < g (TestVector F (X w)) :=
      lt_min one_pos ((sub_pos.mpr hd).trans_le (le_max_right _ _))
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨c,_,hc,hc'⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
  obtain ⟨j₁,h₁⟩ := eventually_atTop.mp
    ((hw F hF g hg hb).eventually (lt_mem_nhds hc'))
  refine ⟨c,ENNReal.ofReal_pos.mp hc,?_⟩
  intro j₀
  let j := max j₁ j₀
  refine ⟨j,le_max_right _ _,thick_of_volume ?_⟩
  let S := {z : Pt | ∀ f ∈ F, |sample (P j) z f - L f| < ε}
  have upper : (∫⁻ z in square, ENNReal.ofReal (g (TestVector F (sample (P j) z)))) ≤
      (volume.restrict square) S := by
    apply lintegral_le_meas
    · intro z
      exact ENNReal.ofReal_le_one.mpr (hb _).2
    · intro z hz
      have hd : ε ≤ dist (TestVector F (sample (P j) z)) (TestVector F L) :=
        le_of_not_gt fun h => hz ((vector_lt hε).mp h)
      simp [g,max_eq_left (sub_nonpos.mpr hd)]
  rw [Measure.restrict_apply' (show MeasurableSet square from measurableSet_Icc)] at upper
  refine (h₁ j (le_max_left _ _)).trans_le (upper.trans (measure_mono ?_))
  exact fun z hz => ⟨(square_mem z).mp hz.2,hz.1⟩

/-- Apply the support classification to an arbitrary probability-space
realization of a weak subsequential limit. Index P by that subsequence. -/
theorem classify_weak (H : LocalClaim) [IsProbabilityMeasure μ]
    (hP : ∀ j, InSquare (P j))
    (hN : ∀ m : ℕ, ∃ j₀ : ℕ, ∀ j ≥ j₀, m ≤ (P j).card)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j ≥ j₀,
      |((P j).card : ℝ)*disp (P j) - gamma| < ε)
    (hw : FiniteWeak P μ X)
    (hX : ∀ f : Pt → ℝ, Test f → Measurable fun w => X w f)
    (hs : TestSupport μ X L) : GoldenLawSupport L :=
  H P hP hN ha L (hw.localSupport hX hs)

end Golden.Rigid
end
end PartRigidProbability

/- Golden.CoerciveReverseBase -/
section PartCoerciveReverseBase
noncomputable section
namespace Golden.Reverse

def q : ℝ := phi^8

def pair : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | j+1 => let p := pair j
           (34*p.1 + 21*p.2, 21*p.1 + 13*p.2)

def H (j : ℕ) : ℕ := (pair j).1
def F (j : ℕ) : ℕ := (pair j).2

def B : ℕ → ℕ
  | 0 => 0
  | j+1 => B j + F (j+1)

def g (u x : ℝ) : ℝ := (⌊x+u⌋ : ℝ) - (⌊x⌋ : ℝ)

def L (n : ℕ) (u a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, g u (a + (k:ℝ)*phi)

def Good (m : ℕ) (u : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ m → ∃ z : ℤ,
    (z:ℝ) + 1/4 ≤ (F j:ℝ)*u ∧ (F j:ℝ)*u ≤ (z:ℝ) + 1/3

def Choice : Prop :=
  ∀ (m : ℕ) (V : ℝ), 1 ≤ m → 10000*(q^m)^2 ≤ V →
    ∃ (t : ℕ) (u : ℝ) (z : ℤ), 0 < t ∧ 3/2 ≤ u ∧ u ≤ 8/5 ∧
      (((B m + t : ℕ):ℝ)*u = V) ∧ Good m u ∧
      0 < (t:ℝ)*phi - (z:ℝ) ∧ (t:ℝ)*phi - (z:ℝ) < 1/(128*q^m)

def Long : Prop :=
  ∀ (m t : ℕ) (u : ℝ) (z : ℤ), 1 ≤ m → 0 < t →
    0 < (t:ℝ)*phi - (z:ℝ) → (t:ℝ)*phi - (z:ℝ) < 1/(128*q^m) →
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/(8*q^m) ∧ L t u θ < (t:ℝ)*u + 2

def Shortage : Prop :=
  ∀ (m : ℕ) (V : ℝ), 1 ≤ m → 10000*(q^m)^2 ≤ V →
    ∃ (n : ℕ) (u a : ℝ), 0 < n ∧ 3/2 ≤ u ∧ u ≤ 8/5 ∧
      (n:ℝ)*u = V ∧ L n u a < V - (m:ℝ)/4 + 2

theorem q_eq : q = 21*phi + 13 := by
  have he : phi^4 = 3*phi + 2 := by
    rw [show phi^4 = (phi^2)^2 by ring, phi_sq]
    nlinarith only [phi_sq]
  unfold q
  rw [show phi^8 = (phi^4)^2 by ring, he]
  nlinarith only [phi_sq]

theorem q_lo : 40 < q := by linarith [q_eq, phi_bounds.1]
theorem q_hi : q < 48 := by linarith [q_eq, phi_bounds.2]
theorem q_pos : 0 < q := by linarith [q_lo]

theorem L_add (d e : ℕ) (u a : ℝ) :
    L (d+e) u a = L d u a + L e u (a + (d:ℝ)*phi) := by
  unfold L
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_add, add_mul, add_assoc]

theorem g_period (u x : ℝ) (z : ℤ) : g u (x+(z:ℝ)) = g u x := by
  unfold g
  rw [show x + (z:ℝ) + u = x + u + z by ring, Int.floor_add_intCast, Int.floor_add_intCast]
  push_cast
  ring

end Golden.Reverse
end
end PartCoerciveReverseBase

/- Golden.CoerciveReverseFib -/
section PartCoerciveReverseFib
noncomputable section
namespace Golden.Reverse

theorem H_succ (j : ℕ) :
    (H (j+1):ℝ) = 34*(H j:ℝ)+21*(F j:ℝ) := by
  change ((34 * H j + 21 * F j : ℕ):ℝ) = _
  push_cast
  rfl

theorem F_succ (j : ℕ) :
    (F (j+1):ℝ) = 21*(H j:ℝ)+13*(F j:ℝ) := by
  change ((21 * H j + 13 * F j : ℕ):ℝ) = _
  push_cast
  rfl

theorem F_one : F 1 = 21 := rfl

theorem fib_left (j : ℕ) : (H j:ℝ) - (F j:ℝ)*phi = 1/q^j := by
  induction j with
  | zero => norm_num [H, F, pair]
  | succ j ih =>
    have hp := q_pos
    rw [H_succ, F_succ, pow_succ, ← div_div]
    rw [← ih, eq_div_iff hp.ne', q_eq]
    linarith only [congrArg (fun x : ℝ => (H j:ℝ)*x) phi_sq,
      congrArg (fun x : ℝ => (F j:ℝ)*x) phi_sq]

theorem fib_right (j : ℕ) : (H j:ℝ) - (F j:ℝ)*(1-phi) = q^j := by
  induction j with
  | zero => norm_num [H, F, pair]
  | succ j ih =>
    rw [H_succ, F_succ, pow_succ, ← ih, q_eq]
    linarith only [congrArg (fun x : ℝ => (F j:ℝ)*x) phi_sq]

theorem F_growth (j : ℕ) : q * (F j:ℝ) < (F (j+1):ℝ) := by
  have hp := q_pos
  have hpos : 0 < 1/q^j := by positivity
  rw [q_eq, F_succ]
  linarith only [fib_left j, hpos]

theorem F_pos {j : ℕ} (hj : 1 ≤ j) : 0 < F j := by
  cases j with
  | zero => omega
  | succ j =>
    have hp := (mul_nonneg q_pos.le (Nat.cast_nonneg (α := ℝ) (F j))).trans_lt (F_growth j)
    exact Nat.cast_pos.mp hp

theorem F_bound (j : ℕ) : (F j:ℝ) < q^j/2 := by
  have hp := q_pos
  have hpos : 0 < 1/q^j := by positivity
  have hphi : 3/2 ≤ phi := by linarith [phi_bounds.1]
  have hh := mul_le_mul_of_nonneg_left hphi (Nat.cast_nonneg (α := ℝ) (F j))
  linarith only [fib_left j, fib_right j, hh, hpos]

end Golden.Reverse
end
end PartCoerciveReverseFib

/- Golden.CoerciveReverseGrid -/
section PartCoerciveReverseGrid
noncomputable section
namespace Golden.Reverse

/-- The convergent numerator is its own multiplicative inverse
modulo the denominator. We use the real identity before clearing floors. -/
theorem fib_bezout (j : ℕ) :
    (H j:ℝ)^2 = 1 + (F j:ℝ)*((H j:ℝ)+(F j:ℝ)) := by
  have hp := pow_pos q_pos j
  have hh : ((H j:ℝ) - (F j:ℝ)*phi)*((H j:ℝ) - (F j:ℝ)*(1-phi)) = 1 := by
    rw [fib_left, fib_right, div_mul_cancel₀ _ hp.ne']
  linarith only [hh, congrArg (fun x : ℝ => (F j:ℝ)^2*x) phi_sq]

/-- A rightward perturbation strictly below one unit in an integer
numerator cannot change the floor of the quotient. -/
theorem floor_grid {n : ℕ} (hn : 0 < n) {z : ℤ} {x : ℝ}
    (hl : (z:ℝ) ≤ (n:ℝ)*x) (hu : (n:ℝ)*x < (z:ℝ)+1) :
    ⌊x⌋ = ⌊(z:ℝ)/(n:ℝ)⌋ := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let k := ⌊(z:ℝ)/(n:ℝ)⌋
  have hk : (n:ℝ)*k ≤ (z:ℝ) := (le_div_iff₀' hp).mp (Int.floor_le _)
  have hk' : (z:ℝ) < (n:ℝ)*((k:ℝ)+1) := (div_lt_iff₀' hp).mp (Int.lt_floor_add_one _)
  have hki : z < (n:ℤ)*(k+1) := by exact_mod_cast hk'
  have hii : z+1 ≤ (n:ℤ)*(k+1) := hki
  have hrr : (z:ℝ)+1 ≤ (n:ℝ)*((k:ℝ)+1) := by exact_mod_cast hii
  exact Int.floor_eq_iff.mpr ⟨(mul_le_mul_iff_right₀ hp).mp (hk.trans hl),
    (mul_lt_mul_iff_right₀ hp).mp (hu.trans_le hrr)⟩

theorem periodic_sum (n : ℕ) (f : ℤ → ℝ)
    (h : ∀ k : ℤ, f (k + n) = f k) (d : ℤ) :
    (∑ k ∈ Finset.range n, f ((k:ℤ) + d)) = ∑ k ∈ Finset.range n, f (k:ℤ) := by
  let S := fun a : ℤ => ∑ k ∈ Finset.range n, f ((k:ℤ) + a)
  have step (a : ℤ) : S (a + 1) = S a := by
    have hh := (Finset.sum_range_succ' (fun i : ℕ => f ((i:ℤ)+a)) n).symm.trans
      (Finset.sum_range_succ (fun i : ℕ => f ((i:ℤ)+a)) n)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add,
      show (n:ℤ)+a = a+n by ring, h] at hh
    have he : ∀ k : ℕ, (k:ℤ)+1+a = k+(a+1) := by intro k; ring
    simp only [he] at hh
    exact add_right_cancel hh
  have hs : S d = S 0 := by
    induction d using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (step k).trans ih
    | pred k ih =>
      rw [← step, sub_add_cancel]
      exact ih
  simpa only [S, add_zero] using hs

def saw (x : ℝ) : ℝ := (⌊x⌋:ℝ) - x

theorem saw_int (x : ℝ) (a : ℤ) : saw (x + (a:ℝ)) = saw x := by
  unfold saw
  rw [Int.floor_add_intCast]
  push_cast
  ring

theorem grid_sum (j : ℕ) (hj : 1 ≤ j) (z : ℤ) :
    (∑ k ∈ Finset.range (F j),
      ((⌊((k:ℝ)*H j + (z:ℝ))/(F j:ℝ)⌋:ℝ) -
       (⌊((k:ℝ)*H j)/(F j:ℝ)⌋:ℝ))) = (z:ℝ) := by
  have hp : 0 < (F j:ℝ) := Nat.cast_pos.mpr (F_pos hj)
  let P : ℤ → ℝ := fun k => saw ((k:ℝ)*H j/(F j:ℝ))
  have hper (k : ℤ) : P (k + F j) = P k := by
    unfold P
    push_cast
    rw [show ((k:ℝ)+F j)*H j/(F j:ℝ) = (k:ℝ)*H j/(F j:ℝ) + ((H j:ℤ):ℝ) by
      push_cast; field_simp]
    exact saw_int _ _
  let d : ℤ := z*(H j:ℤ)
  have hshift (k : ℕ) :
      P ((k:ℤ)+d) = saw (((k:ℝ)*H j + (z:ℝ))/(F j:ℝ)) := by
    unfold P d
    rw [show ((((k:ℤ)+z*(H j:ℤ)):ℤ):ℝ)*H j/(F j:ℝ) =
        ((k:ℝ)*H j + (z:ℝ))/(F j:ℝ) + ((z*((H j:ℤ)+(F j:ℤ)):ℤ):ℝ) by
      push_cast
      field_simp
      linarith only [congrArg (fun x : ℝ => (z:ℝ)*x) (fib_bezout j)]]
    exact saw_int _ _
  calc
    _ = ∑ k ∈ Finset.range (F j),
        ((z:ℝ)/(F j:ℝ) + P ((k:ℤ)+d) - P (k:ℤ)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hshift]
      unfold P saw
      push_cast
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        periodic_sum (F j) P hper d, add_sub_cancel_right, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp

end Golden.Reverse
end
end PartCoerciveReverseGrid

/- Golden.CoerciveReverseBlock -/
section PartCoerciveReverseBlock
noncomputable section
namespace Golden.Reverse

theorem L_int (n : ℕ) (u a : ℝ) (z : ℤ) : L n u (a+(z:ℝ)) = L n u a := by
  unfold L
  apply Finset.sum_congr rfl
  intro k _
  rw [show a + (z:ℝ) + k*phi = a + k*phi + z by ring, g_period]

/-- The error in a grid numerator is strictly below 3/5 and positive,
even at k = 0. It is essential to use the phases of the *preceding*
blocks in increasing order. -/
theorem numerator {j k : ℕ} {θ : ℝ} (hj : 1 ≤ j) (hk : k < F j)
    (hθ : 0 < θ) (hθ' : θ < 1/(8*q^j)) :
    (k:ℝ)*H j ≤ (F j:ℝ)*(θ+1/q^j+(k:ℝ)*phi) ∧
    (F j:ℝ)*(θ+1/q^j+(k:ℝ)*phi) < (k:ℝ)*H j + 3/5 := by
  have hp := pow_pos q_pos j
  have hi : 0 < 1/q^j := by positivity
  have hf : 0 < (F j:ℝ) := Nat.cast_pos.mpr (F_pos hj)
  have hh : (k:ℝ) < F j := by exact_mod_cast hk
  have he : (F j:ℝ)*(θ+1/q^j+(k:ℝ)*phi) =
      (k:ℝ)*H j + (F j:ℝ)*(θ+1/q^j) - (k:ℝ)*(1/q^j) := by
    linarith only [congrArg (fun x : ℝ => (k:ℝ)*x) (fib_left j)]
  rw [he]
  constructor
  · linarith only [mul_pos hf hθ, mul_lt_mul_of_pos_right hh hi]
  · have hu : (F j:ℝ)*(θ+1/q^j) < 3/5 := by
      calc
        _ < q^j/2*(1/(8*q^j)+1/q^j) :=
          mul_lt_mul (F_bound j) (by linarith) (by positivity) (by positivity)
        _ = 9/16 := by field_simp; ring
        _ < (3:ℝ)/5 := by norm_num
    linarith only [hu, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hi.le]

theorem block_exact {j : ℕ} {θ u : ℝ} {z : ℤ} (hj : 1 ≤ j)
    (hθ : 0 < θ) (hθ' : θ < 1/(8*q^j))
    (hz : (z:ℝ) + 1/4 ≤ (F j:ℝ)*u) (hz' : (F j:ℝ)*u ≤ (z:ℝ)+1/3) :
    L (F j) u (θ + 1/q^j) = (z:ℝ) := by
  rw [← grid_sum j hj z]
  unfold L
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hl,hr⟩ := numerator hj (Finset.mem_range.mp hk) hθ hθ'
  have h1 := floor_grid (F_pos hj) (z := (k:ℤ)*H j) (x := θ+1/q^j+(k:ℝ)*phi)
    (by push_cast; exact hl) (by push_cast; linarith only [hr])
  have h2 := floor_grid (F_pos hj) (z := (k:ℤ)*H j + z) (x := θ+1/q^j+(k:ℝ)*phi+u)
    (by push_cast; linarith only [hl,hz]) (by push_cast; linarith only [hr,hz'])
  push_cast at h1 h2
  unfold g
  rw [h2, h1]

theorem next_phase {j : ℕ} {θ : ℝ} (hθ : θ < 1/(8*q^(j+1))) :
    θ + 1/q^(j+1) < 1/(8*q^j) := by
  have hp := pow_pos q_pos j
  have hq := q_pos
  apply (add_lt_add_left hθ (1/q^(j+1))).trans
  rw [pow_succ]
  field_simp
  linarith [q_lo]

theorem prefix_bound (m : ℕ) (u θ : ℝ) (hg : Good m u)
    (hθ : 0 < θ) (hθ' : θ < 1/(8*q^m)) :
    L (B m) u (θ-(B m:ℝ)*phi) ≤ (B m:ℝ)*u - (m:ℝ)/4 := by
  induction m generalizing θ with
  | zero => simp [B, L]
  | succ j ih =>
    have hp := pow_pos q_pos (j+1)
    have hgp : Good j u := fun i hi hi' => hg i hi (Nat.le.step hi')
    obtain ⟨z,hz,hz'⟩ := hg (j+1) (by omega) le_rfl
    have hshort := block_exact (j := j+1) (by omega) hθ hθ' hz hz'
    have hpre := ih (θ+1/q^(j+1)) hgp (by positivity) (next_phase hθ')
    have he : θ - ((B (j+1)):ℝ)*phi =
        θ + 1/q^(j+1) - (B j:ℝ)*phi + Int.cast (-(H (j+1):ℤ)) := by
      rw [B]
      push_cast
      linarith only [fib_left (j+1)]
    rw [he, L_int, B, L_add, sub_add_cancel, hshort]
    push_cast
    linarith only [hpre, hz]

end Golden.Reverse
end
end PartCoerciveReverseBlock

/- Golden.CoerciveReverse -/
section PartCoerciveReverse
noncomputable section
namespace Golden.Reverse

/-- Select the width and long block together. The preceding blocks are
placed so that each one contributes its prescribed one-sided deficit. -/
theorem shortage_of (hc : Choice) (hl : Long) : Shortage := by
  intro m V hm hV
  obtain ⟨t,u,z,ht,hul,huh,he,hg,hz,hz'⟩ := hc m V hm hV
  obtain ⟨θ,hθ,hθ',hcount⟩ := hl m t u z hm ht hz hz'
  have hb := prefix_bound m u θ hg hθ hθ'
  refine ⟨B m + t, u, θ-(B m:ℝ)*phi, by omega, hul, huh, he, ?_⟩
  rw [L_add, sub_add_cancel]
  push_cast at he
  linarith only [hb, hcount, he]

end Golden.Reverse
end
end PartCoerciveReverse

/- Golden.RigidReverseHit -/
section PartRigidReverseHit
noncomputable section
namespace Golden.Reverse

/-- A short open interval is hit by an integer-indexed orbit segment.
The two strict inequalities survive subtraction of the lattice coordinates. -/
theorem int_hit {A B α β : ℝ} (hd : 0 < β - α) (hd1 : β - α ≤ 1)
    (ha : phi^3 < (β - α) * (Real.sqrt 5 * (B - A) - (β - α))) :
    ∃ k z : ℤ, A < (k:ℝ) ∧ (k:ℝ) < B ∧ α < (z:ℝ) - (k:ℝ)*phi ∧
      (z:ℝ) - (k:ℝ)*phi < β := by
  have ha' : phi^3 <
      (β - α) * ((α + Real.sqrt 5 * B) - (β + Real.sqrt 5 * A)) := by
    linarith only [ha]
  have hh : β + Real.sqrt 5 * A < α + Real.sqrt 5 * B := by
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hn)
    exact (pow_pos phi_pos 3).not_ge (ha'.le.trans hz)
  obtain ⟨z,k,hx,hx',hy,hy'⟩ := Upper.hit (sub_pos.mp hd) hd1 hh ha'
  rw [Upper.Y_eq] at hy hy'
  refine ⟨k,z,?_,?_,hx,hx'⟩
  · exact (mul_lt_mul_iff_right₀ root5_pos).mp (by linarith only [hx',hy])
  · exact (mul_lt_mul_iff_right₀ root5_pos).mp (by linarith only [hx,hy'])

end Golden.Reverse
end
end PartRigidReverseHit

/- Golden.EnvelopeReverse -/
section PartEnvelopeReverse
noncomputable section
namespace Golden.Reverse

private theorem prefix_lt (m : ℕ) : (B m:ℝ) < q^m := by
  induction m with
  | zero => norm_num [B]
  | succ m ih =>
    have hnext : 40 * q^m < q^(m+1) := by
      rw [pow_succ, mul_comm]
      exact mul_lt_mul_of_pos_left q_lo (pow_pos q_pos m)
    change ((B m + F (m+1) : ℕ) : ℝ) < q^(m+1)
    rw [Nat.cast_add]
    linarith [F_bound (m+1), pow_pos q_pos m]

/-- Keep a complete interval of good widths. The length condition permits
an integer shift by the ceiling at the next scale. -/
private theorem nested_width (m : ℕ) :
    ∃ l h : ℝ, 3/2 ≤ l ∧ h ≤ 8/5 ∧ l < h ∧
      2 ≤ (F (m+1):ℝ)*(h-l) ∧ (1 ≤ m → 2 ≤ 12*q^m*(h-l)) ∧
      ∀ u : ℝ, l ≤ u → u ≤ h → Good m u := by
  induction m with
  | zero =>
    refine ⟨3/2, 8/5, le_rfl, le_rfl, by norm_num, ?_, ?_, ?_⟩
    · norm_num [F_one]
    · intro hm
      omega
    · intro u _ _ j hj hj'
      omega
  | succ m ih =>
    obtain ⟨l, h, ll, hh, lh, hwide, _, good⟩ := ih
    let x : ℝ := F (m+1)
    have xp : 0 < x := by
      change 2 ≤ x * (h-l) at hwide
      exact pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hwide) (sub_nonneg.mpr lh.le)
    let z : ℤ := ⌈x*l⌉
    have zl : x*l ≤ (z:ℝ) := Int.le_ceil _
    have zu : (z:ℝ) < x*l+1 := Int.ceil_lt_add_one _
    let l' := ((z:ℝ)+1/4)/x
    let h' := ((z:ℝ)+1/3)/x
    have el : x*l' = (z:ℝ)+1/4 := mul_div_cancel₀ _ xp.ne'
    have eh : x*h' = (z:ℝ)+1/3 := mul_div_cancel₀ _ xp.ne'
    have sl : l ≤ l' := (mul_le_mul_iff_right₀ xp).mp (by linarith)
    have sh : h' ≤ h := by
      change 2 ≤ x * (h-l) at hwide
      exact (mul_le_mul_iff_right₀ xp).mp (by linarith)
    have lh' : l' < h' := (mul_lt_mul_iff_right₀ xp).mp (by linarith)
    have hlen : x*(h'-l') = 1/12 := by linarith
    refine ⟨l', h', ll.trans sl, sh.trans hh, lh', ?_, ?_, ?_⟩
    · have hg : 40*x < (F (m+1+1):ℝ) :=
        (mul_lt_mul_of_pos_right q_lo xp).trans (F_growth (m+1))
      linarith [mul_lt_mul_of_pos_right hg (sub_pos.mpr lh')]
    · intro _
      have hb : x < q^(m+1)/2 := F_bound (m+1)
      linarith [mul_lt_mul_of_pos_right hb (sub_pos.mpr lh')]
    · intro u hu hu' j hj hj'
      rcases Nat.eq_or_lt_of_le hj' with rfl | hj''
      · refine ⟨z, ?_, ?_⟩
        · exact el.symm.le.trans (mul_le_mul_of_nonneg_left hu xp.le)
        · exact (mul_le_mul_of_nonneg_left hu' xp.le).trans eh.le
      · exact good u (sl.trans hu) (hu'.trans sh) j hj (Nat.le_of_lt_succ hj'')

private theorem return_on {A C Q : ℝ} (hQ : 1 ≤ Q) (hspan : 400*Q < C-A) :
    ∃ k z : ℤ, A < (k:ℝ) ∧ (k:ℝ) < C ∧
      0 < (k:ℝ)*phi - (z:ℝ) ∧ (k:ℝ)*phi - (z:ℝ) < 1/(128*Q) := by
  have Qp : 0 < Q := by linarith
  let ε := 1/(128*Q)
  have ep : 0 < ε := by unfold ε; positivity
  have eu : ε ≤ 1 := (div_le_iff₀ (by positivity : 0 < 128*Q)).mpr (by linarith)
  have ee : ε * (128*Q) = 1 := div_mul_cancel₀ _ (by positivity)
  have hφ : phi^3 < 5 := by
    rw [pow_succ, phi_sq]
    nlinarith [phi_sq, phi_bounds.2]
  have hh : 800*Q < Real.sqrt 5 * (C-A) := by
    have hw : 0 < C-A := by linarith
    linarith [mul_lt_mul_of_pos_right (show 2 < Real.sqrt 5 by linarith [root5_bounds.1]) hw]
  have hv : phi^3 < ε*(Real.sqrt 5 * (C-A) - ε) := by
    have hh' : 5*(128*Q) < Real.sqrt 5*(C-A)-ε := by linarith
    linarith [mul_lt_mul_of_pos_left hh' ep]
  have e0 : (0:ℝ) - -ε = ε := by ring
  obtain ⟨k,z,hk,hk',hz,hz'⟩ :=
    int_hit (A := A) (B := C) (α := -ε) (β := 0)
      (e0.symm ▸ ep) (by rw [e0]; exact eu) (by rw [e0]; exact hv)
  exact ⟨k,z,hk,hk',by linarith only [hz'],by change _ < ε; linarith only [hz]⟩

private theorem spread {l h V Q : ℝ} (hl : 3/2 ≤ l) (hh : h ≤ 8/5)
    (lh : l < h) (hlen : 2 ≤ 12*Q*(h-l)) (hQ : 0 < Q) (hV : 10000*Q^2 ≤ V) :
    400*Q < V/l - V/h := by
  have lp : 0 < l := by linarith
  have hp : 0 < h := lp.trans lh
  have hs : l*h ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right (show l ≤ 2 by linarith) hp.le]
  have hv : 400*Q*(l*h) < V*(h-l) := calc
    _ ≤ 400*Q*4 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ < 10000*Q^2*(h-l) := by linarith [mul_le_mul_of_nonneg_left hlen hQ.le]
    _ ≤ V*(h-l) := mul_le_mul_of_nonneg_right hV (sub_nonneg.mpr lh.le)
  field_simp
  linarith only [hv]

/-- Choose an exact-area strip with a good width and a long block
returning to within the required spacing of the initial phase. -/
theorem choice_bound : Choice := by
  intro m V hm hV
  obtain ⟨l,h,hl,hh,lh,_,hlen,hgood⟩ := nested_width m
  have lp : 0 < l := by linarith
  have hp : 0 < h := lp.trans lh
  have hQ : 1 ≤ q^m := one_le_pow₀ (by linarith [q_lo])
  have Qp : 0 < q^m := pow_pos q_pos m
  have hspan : 400*q^m < (V/l - (B m:ℝ)) - (V/h - (B m:ℝ)) := by
    linarith only [spread hl hh lh (hlen hm) Qp hV]
  obtain ⟨k,z,hk,hk',hz,hz'⟩ := return_on hQ hspan
  have hbp : (B m:ℝ) < V/h := by
    apply (lt_div_iff₀ hp).mpr
    calc
      _ < q^m*h := mul_lt_mul_of_pos_right (prefix_lt m) hp
      _ ≤ q^m*2 := mul_le_mul_of_nonneg_left (by linarith) Qp.le
      _ < V := by nlinarith [mul_le_mul_of_nonneg_left hQ Qp.le]
  have kp : 0 < (k:ℝ) := by linarith only [hk,hbp]
  have kpos : 0 < k := by exact_mod_cast kp
  let t := k.toNat
  have et : (t:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg kpos.le
  let n : ℝ := (B m:ℝ) + (k:ℝ)
  have np : 0 < n := by unfold n; positivity
  have hi : V/h < n := by unfold n; linarith only [hk]
  have lo : n < V/l := by unfold n; linarith only [hk']
  have lu : l ≤ V/n :=
    (le_div_iff₀ np).mpr (by linarith only [(lt_div_iff₀ lp).mp lo])
  have uh : V/n ≤ h :=
    (div_le_iff₀ np).mpr (by linarith only [(div_lt_iff₀ hp).mp hi])
  refine ⟨t,V/n,z,by unfold t; omega,hl.trans lu,uh.trans hh,?_,
    hgood _ lu uh,by rw [et]; exact hz,by rw [et]; exact hz'⟩
  rw [Nat.cast_add, et]
  exact mul_div_cancel₀ _ np.ne'

end Golden.Reverse
end
end PartEnvelopeReverse

/- Golden.RigidReverseSpacing -/
section PartRigidReverseSpacing
noncomputable section
namespace Golden.Reverse

/-- Irrationality by descent on the positive denominator. -/
theorem nonintegral_phi (d : ℕ) (hd : 0 < d) (z : ℤ) : (z : ℝ) ≠ (d : ℝ)*phi := by
  induction d using Nat.strong_induction_on generalizing z with
  | h d ih =>
    intro he
    have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    have h0 : 0 < z - (d:ℤ) := by
      have h : (0:ℝ) < (z:ℝ) - d := by
        linarith only [he,mul_lt_mul_of_pos_left (show 1 < phi by linarith [phi_bounds.1]) hp]
      exact_mod_cast h
    have h1 : z - (d:ℤ) < (d:ℤ) := by
      have h : (z:ℝ) - d < (d:ℝ) := by
        linarith only [he,mul_lt_mul_of_pos_left (show phi < 2 by linarith [phi_bounds.2]) hp]
      exact_mod_cast h
    let n := (z - (d:ℤ)).toNat
    have hn : (n:ℤ) = z - (d:ℤ) := Int.toNat_of_nonneg h0.le
    have hn' : (n:ℝ) = (z:ℝ) - (d:ℝ) := by exact_mod_cast hn
    apply ih n (by omega) (by omega) (d:ℤ)
    rw [Int.cast_natCast,hn',he]
    linarith only [congrArg (fun a : ℝ => (d:ℝ)*a) phi_sq]

theorem norm_lower (d : ℕ) (hd : 0 < d) (z : ℤ) :
    1 ≤ |(z:ℝ) - d*phi| * |(z:ℝ) - d*(1-phi)| := by
  let k := z*z - (d:ℤ)*z - (d:ℤ)*d
  have he : (k:ℝ) = ((z:ℝ)-d*phi)*((z:ℝ)-d*(1-phi)) := by
    unfold k
    push_cast
    linarith only [congrArg (fun a : ℝ => (d:ℝ)^2*a) phi_sq]
  have h₁ : (z:ℝ)-d*phi ≠ 0 := sub_ne_zero.mpr (nonintegral_phi d hd z)
  have h₂ : (z:ℝ)-d*(1-phi) ≠ 0 := by
    intro h
    apply nonintegral_phi d hd ((d:ℤ)-z)
    push_cast
    linarith only [h]
  have hk : k ≠ 0 := by
    intro h
    have h' : (k:ℝ) = 0 := by exact_mod_cast h
    exact mul_ne_zero h₁ h₂ (he.symm.trans h')
  rw [← abs_mul, ← he]
  rcases lt_or_gt_of_ne hk with hn|hp
  · have h : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [neg_le_abs (k:ℝ)]
  · have h : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    exact h.trans (le_abs_self _)

/-- No two of the first 32Q orbit points are closer than 1/(128Q)
modulo the integers. -/
theorem spacing {Q : ℝ} (hQ : 1 ≤ Q) {d : ℕ} (hd : 0 < d)
    (hdQ : (d:ℝ) < 32*Q) (z : ℤ) :
    1 / (128*Q) < |(z:ℝ) - d*phi| := by
  by_contra! hsmall
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hq : 0 < 128*Q := by linarith
  have he : 1/(128*Q) ≤ 1 := (div_le_iff₀ hq).mpr (by linarith)
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hsmall.trans he)
  have hr : (d:ℝ)*Real.sqrt 5 < 96*Q := by
    linarith only [hdQ,mul_lt_mul_of_pos_left (show Real.sqrt 5 < 3 by
      linarith [root5_bounds.2]) hp]
  have h₀ := mul_pos hp root5_pos
  rw [Upper.sqrt_eq] at hr h₀
  have hv : |(z:ℝ) - d*(1-phi)| < 128*Q :=
    abs_lt.mpr ⟨by linarith only [hlo,h₀,hQ],by linarith only [hhi,hr,hQ]⟩
  have hprod := (mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hv (one_div_pos.mpr hq))
  rw [div_mul_cancel₀ _ hq.ne'] at hprod
  exact (norm_lower d hd z).not_gt hprod

end Golden.Reverse
end
end PartRigidReverseSpacing

/- Golden.RigidReverseMove -/
section PartRigidReverseMove
noncomputable section
open scoped Classical
namespace Golden.Reverse

lemma row_telescope (t : ℕ) (u x : ℝ) :
    (∑ j ∈ Finset.range t, g u (j*u+x)) =
      (⌊x+(t:ℝ)*u⌋ : ℝ) - (⌊x⌋ : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ,ih,g,Nat.cast_succ,
      show x + ((t:ℝ)+1)*u = (t:ℝ)*u + x + u by ring,
      show x + (t:ℝ)*u = (t:ℝ)*u + x by ring]
    ring

/-- A finite double sum replaces averaging over phases. -/
theorem low_phase {t : ℕ} (ht : 0 < t) (u : ℝ) :
    ∃ a : ℝ, L t u a < (t:ℝ)*u + 1 := by
  have hsum : (∑ j ∈ Finset.range t, L t u (j*u)) <
      ∑ _k ∈ Finset.range t, ((t:ℝ)*u+1) := by
    unfold L
    rw [Finset.sum_comm]
    apply Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr ht⟩
    intro k _
    rw [row_telescope]
    linarith only [Int.floor_le ((k:ℝ)*phi+(t:ℝ)*u),Int.lt_floor_add_one ((k:ℝ)*phi)]
  by_contra! h
  exact hsum.not_ge (Finset.sum_le_sum (fun j _ => h (j*u)))

lemma g_change {u x δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    g u (x+δ) - g u x ≤ 1 ∧
    (0 < g u (x+δ) - g u x → ∃ z : ℤ, x+u < (z:ℝ) ∧ (z:ℝ) ≤ x+u+δ) := by
  have hlo : (⌊x⌋ : ℝ) ≤ (⌊x+δ⌋ : ℝ) := by
    exact_mod_cast Int.floor_mono (show x ≤ x+δ by linarith)
  unfold g
  constructor
  · have h₁ : ⌊x+δ+u⌋ ≤ ⌊x+u⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith)
    have h₂ : (⌊x+δ+u⌋ : ℝ) ≤ (⌊x+u⌋ : ℝ) + 1 := by exact_mod_cast h₁
    linarith only [hlo,h₂]
  · intro h
    refine ⟨⌊x+δ+u⌋,?_,by linarith only [Int.floor_le (x+δ+u)]⟩
    by_contra! hn
    have h₁ : ⌊x+δ+u⌋ ≤ ⌊x+u⌋ := Int.le_floor.mpr hn
    have h₂ : (⌊x+δ+u⌋ : ℝ) ≤ (⌊x+u⌋ : ℝ) := by exact_mod_cast h₁
    linarith only [h,hlo,h₂]

lemma only_one {Q δ : ℝ} {J : ℕ} (hQ : 1 ≤ Q) (hJ : (J:ℝ) < 32*Q)
    (hδ : 0 < δ) (hδ' : δ < 1/(128*Q)) (a u : ℝ) {i j : ℕ}
    (hij : i < j) (hj : j < J)
    (hi' : 0 < g u (a+i*phi+δ) - g u (a+i*phi))
    (hj' : 0 < g u (a+j*phi+δ) - g u (a+j*phi)) : False := by
  have hsmall : δ ≤ 1 := hδ'.le.trans
    ((div_le_iff₀ (show 0 < 128*Q by linarith)).mpr (by linarith))
  obtain ⟨z,hz,hz'⟩ := (g_change hδ hsmall).2 hi'
  obtain ⟨w,hw,hw'⟩ := (g_change hδ hsmall).2 hj'
  have hlt : ((j-i:ℕ):ℝ) < 32*Q :=
    (show ((j-i:ℕ):ℝ) < J by exact_mod_cast (show j-i<J by omega)).trans hJ
  have h := spacing hQ (Nat.sub_pos_of_lt hij) hlt (w-z)
  rw [Nat.cast_sub hij.le,Int.cast_sub] at h
  have hab : |((w:ℝ)-z) - ((j:ℝ)-i)*phi| < δ :=
    abs_lt.mpr ⟨by linarith only [hz',hw],by linarith only [hw',hz]⟩
  exact (hab.trans hδ').not_ge h.le

theorem move_cost {Q δ : ℝ} {J : ℕ} (hQ : 1 ≤ Q) (hJ : (J:ℝ) < 32*Q)
    (hδ : 0 < δ) (hδ' : δ < 1/(128*Q)) (a u : ℝ) :
    (∑ i ∈ Finset.range J, (g u (a+i*phi+δ) - g u (a+i*phi))) ≤ 1 := by
  let f := fun i : ℕ => g u (a+i*phi+δ) - g u (a+i*phi)
  change (∑ i ∈ Finset.range J, f i) ≤ 1
  by_cases hp : ∃ i ∈ Finset.range J, 0 < f i
  · obtain ⟨i,hi,hi'⟩ := hp
    have hsmall : δ ≤ 1 := hδ'.le.trans
      ((div_le_iff₀ (show 0 < 128*Q by linarith)).mpr (by linarith))
    calc
      _ ≤ ∑ j ∈ Finset.range J, if j = i then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases he : j = i
        · rw [if_pos he]
          exact (g_change hδ hsmall).1
        rw [if_neg he]
        apply le_of_not_gt
        intro hj'
        rcases lt_or_gt_of_ne he with hl|hl
        · exact only_one hQ hJ hδ hδ' a u hl (Finset.mem_range.mp hi) hj' hi'
        · exact only_one hQ hJ hδ hδ' a u hl (Finset.mem_range.mp hj) hi' hj'
      _ = 1 := by simp [hi]
  · push Not at hp
    exact (Finset.sum_nonpos hp).trans zero_le_one

end Golden.Reverse
end
end PartRigidReverseMove

/- Golden.RigidReverse -/
section PartRigidReverse
noncomputable section
namespace Golden.Reverse

lemma L_int_period (t : ℕ) (u a : ℝ) (z : ℤ) : L t u (a-(z:ℝ)) = L t u a := by
  unfold L
  apply Finset.sum_congr rfl
  intro i _
  rw [show a - (z:ℝ) + i*phi = (a+i*phi)+((-z:ℤ):ℝ) by push_cast; ring,
    g_period]

/-- Changing a block phase by J orbit steps costs at most one, even for
large J. The estimate uses the near return after t steps, not a bound
of one per shift. -/
theorem move_long {Q : ℝ} {t J : ℕ} (hQ : 1 ≤ Q) (hJ : (J:ℝ) < 32*Q)
    {z : ℤ} (hδ : 0 < (t:ℝ)*phi - (z:ℝ))
    (hδ' : (t:ℝ)*phi - (z:ℝ) < 1/(128*Q)) (a u : ℝ) :
    L t u (a+J*phi) ≤ L t u a + 1 := by
  have hb := L_add J t u a
  rw [Nat.add_comm J t,L_add] at hb
  have hd : L J u (a + (t:ℝ)*phi) - L J u a ≤ 1 := by
    have hp := L_int_period J u (a + (t:ℝ)*phi) z
    rw [← hp]
    unfold L
    rw [← Finset.sum_sub_distrib]
    have hc := move_cost hQ hJ hδ hδ' a u
    refine le_trans (le_of_eq ?_) hc
    apply Finset.sum_congr rfl
    intro i _
    rw [show a + (t:ℝ)*phi - (z:ℝ) + i*phi =
      a + i*phi + ((t:ℝ)*phi - (z:ℝ)) by ring]
  linarith only [hb,hd]

theorem shift_hit {Q : ℝ} (hQ : 1 ≤ Q) (a : ℝ) :
    ∃ J : ℕ, ∃ w : ℤ, 0 < J ∧ (J:ℝ) < 32*Q ∧
      0 < a + J*phi - (w:ℝ) ∧ a + J*phi - (w:ℝ) < 1/(8*Q) := by
  let e := 1/(8*Q)
  have hq : 0 < 8*Q := by linarith
  have he : 0 < e := one_div_pos.mpr hq
  have he' : e ≤ 1 := (div_le_iff₀ hq).mpr (by linarith)
  have hev : e*(8*Q) = 1 := div_mul_cancel₀ _ hq.ne'
  have hs : 2 < Real.sqrt 5 := by linarith [root5_bounds.1]
  have hφ : phi^3 < 5 := by linarith [Upper.phi_cubed,phi_sq,phi_bounds.2]
  have ha : phi^3 < (a-(a-e))*(Real.sqrt 5*(32*Q-0) - (a-(a-e))) := by
    have hsmall := mul_le_mul_of_nonneg_left he' he.le
    have hmain := mul_lt_mul_of_pos_right hs (show 0 < e*(8*Q) by rw [hev]; norm_num)
    linarith only [hmain,hev,he',hsmall,hφ]
  obtain ⟨j,w,hj,hj',hw,hw'⟩ := int_hit
    (show 0 < a - (a-e) by linarith) (by linarith) ha
  have hjpos : 0 < j := by exact_mod_cast hj
  have hn : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hjpos.le
  refine ⟨j.toNat,w,by omega,?_⟩
  rw [hn]
  exact ⟨hj',by linarith only [hw'],by linarith only [hw]⟩

theorem long_bound : Long := by
  intro m t u z _ ht hδ hδ'
  have hQ : 1 ≤ q^m := one_le_pow₀ (by linarith [q_lo])
  obtain ⟨a,ha⟩ := low_phase ht u
  obtain ⟨J,w,_,hJ,hl,hr⟩ := shift_hit hQ a
  refine ⟨a + J*phi - (w:ℝ),hl,hr,?_⟩
  rw [L_int_period]
  linarith only [ha,move_long hQ hJ hδ hδ' a u]

end Golden.Reverse
end
end PartRigidReverse

/- Golden.SweepReverse -/
section PartSweepReverse
/-!
A low count in a prescribed-area golden lattice window gives an upper bound
for finite dispersion. We include the right edge in the count. Any surplus
capacity can be filled inside the closed unit square.
-/

noncomputable section
open scoped Classical
namespace Golden.Reverse
open Upper

/-- Row k includes the right endpoint, so floors suffice even at ties. -/
def row (u a : ℝ) (k : ℕ) : Finset ℤ :=
  Finset.Ioc ⌊a + (k:ℝ)*phi⌋ ⌊a + (k:ℝ)*phi + u⌋

def place (n : ℕ) (u a : ℝ) (k : ℕ) (z : ℤ) : Pt :=
  ((X z k - a) / u, (Y z k - a) / ((n:ℝ)*Real.sqrt 5))

def cloud (n : ℕ) (u a : ℝ) : Finset Pt :=
  (Finset.range n).biUnion fun k => (row u a k).image (place n u a k)

theorem row_iff {k : ℕ} {z : ℤ} {a u : ℝ} :
    z ∈ row u a k ↔ a < X z k ∧ X z k ≤ a + u := by
  rw [row, Finset.mem_Ioc, Int.floor_lt, Int.le_floor, X, Int.cast_natCast]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem row_card {u : ℝ} (hu : 0 ≤ u) (a : ℝ) (k : ℕ) :
    ((row u a k).card:ℝ) = g u (a + (k:ℝ)*phi) := by
  unfold row g
  have h := Int.card_Ioc_of_le ⌊a + (k:ℝ)*phi⌋ ⌊a + (k:ℝ)*phi + u⌋
    (Int.floor_mono (le_add_of_nonneg_right hu))
  exact_mod_cast h

theorem cloud_card (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (a : ℝ) :
    ((cloud n u a).card:ℝ) ≤ L n u a := by
  have h : (cloud n u a).card ≤ ∑ k ∈ Finset.range n, (row u a k).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  unfold L
  simp_rw [← row_card hu]
  exact_mod_cast h

theorem cloud_square {n : ℕ} {u : ℝ} (hn : 0 < n) (hu : 0 < u)
    (hw : u ≤ phi) (a : ℝ) : InSquare (cloud n u a) := by
  intro p hp
  obtain ⟨k,hk,hp'⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp'
  obtain ⟨hx,hx'⟩ := row_iff.mp hz
  have hpos := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hn) root5_pos
  have hkn : (k:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hk
  have hy : a < Y z k := by
    rw [Y_eq, Int.cast_natCast]
    exact hx.trans_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) root5_pos.le))
  have hy' : Y z k ≤ a + (n:ℝ)*Real.sqrt 5 := by
    rw [Y_eq, Int.cast_natCast]
    linarith [mul_le_mul_of_nonneg_right hkn root5_pos.le, phi_bounds.2, root5_bounds.1]
  unfold place
  exact ⟨div_nonneg (sub_nonneg.mpr hx.le) hu.le, (div_le_iff₀ hu).mpr (by linarith),
    div_nonneg (sub_nonneg.mpr hy.le) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- A hit from the infinite lattice in the open window occurs in a counted row. -/
theorem cloud_contains {n : ℕ} {u a : ℝ} {z k : ℤ} (hw : u ≤ phi)
    (hx : a < X z k) (hx' : X z k < a+u) (hy : a < Y z k)
    (hy' : Y z k < a+(n:ℝ)*Real.sqrt 5) :
    ((X z k - a) / u, (Y z k - a) / ((n:ℝ)*Real.sqrt 5)) ∈ cloud n u a := by
  rw [Y_eq] at hy hy'
  have hk : 0 ≤ k := by
    by_contra! hneg
    have h₁ : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right h₁ root5_pos.le, phi_bounds.2, root5_bounds.1]
  have hk' : (k:ℝ) < n :=
    (mul_lt_mul_iff_left₀ root5_pos).mp (by linarith)
  have hkn : k < (n:ℤ) := by exact_mod_cast hk'
  refine Finset.mem_biUnion.mpr ⟨k.toNat,Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨z,?_,?_⟩⟩
  · rw [row_iff, Int.toNat_of_nonneg hk]
    exact ⟨hx,hx'.le⟩
  · unfold place
    rw [Int.toNat_of_nonneg hk]

/-- Here the width may exceed one, but cannot exceed the fundamental unit. -/
theorem hit_to_phi {l r b t : ℝ} (hw : l < r) (hw' : r-l ≤ phi)
    (hh : b < t) (ha : phi^3 < (r-l)*(t-b)) : Hits l r b t := by
  rcases le_or_gt (r-l) 1 with h | h
  · exact hit hw h hh ha
  · exact hit_normal h hw' hh ha

theorem cloud_bound {n : ℕ} {u : ℝ} (hn : 0 < n) (hu : 0 < u)
    (hw : u ≤ phi) (a : ℝ) : disp (cloud n u a) ≤ gamma / ((n:ℝ)*u) := by
  obtain ⟨x,hx,_⟩ := positive_area (cloud n u a)
  refine csSup_le ⟨x,hx⟩ ?_
  rintro _ ⟨l,r,b,t,hl,hlr,hr,hb,hbt,ht,hv,rfl⟩
  by_contra! hbad
  let h := (n:ℝ)*Real.sqrt 5
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 < h := mul_pos hn' root5_pos
  have harea : phi^3 < (a+r*u-(a+l*u))*(a+t*h-(a+b*h)) := by
    rw [volume]
    calc
      _ < (r-l)*(t-b)*((n:ℝ)*u)*Real.sqrt 5 :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ (mul_pos hn' hu)).mp hbad) root5_pos
      _ = _ := by unfold h; ring
  have hwidth : a+r*u-(a+l*u) ≤ phi := by
    linarith [mul_nonneg hl hu.le, mul_le_of_le_one_left hu.le hr]
  obtain ⟨z,k,hx,hx',hy,hy'⟩ := hit_to_phi
    (add_lt_add_right (mul_lt_mul_of_pos_right hlr hu) a) hwidth
    (add_lt_add_right (mul_lt_mul_of_pos_right hbt hh) a) harea
  have hmem := cloud_contains (n := n) (a := a) (z := z) (k := k) hw
    ((le_add_of_nonneg_right (mul_nonneg hl hu.le)).trans_lt hx)
    (hx'.trans_le (by linarith [mul_le_of_le_one_left hu.le hr]))
    ((le_add_of_nonneg_right (mul_nonneg hb hh.le)).trans_lt hy)
    (hy'.trans_le (add_le_add_right (mul_le_of_le_one_left hh.le ht) a))
  exact hv _ hmem ((lt_div_iff₀ hu).mpr (by linarith))
    ((div_lt_iff₀ hu).mpr (by linarith)) ((lt_div_iff₀ hh).mpr (by linarith))
    ((div_lt_iff₀ hh).mpr (by linarith))

/-- Fill to exactly N distinct points, avoiding assumptions about general position. -/
theorem fill_bound {P : Finset Pt} {N : ℕ} (hp : InSquare P) (hc : P.card ≤ N) :
    d N ≤ disp P := by
  obtain ⟨Q,hq,hqc⟩ := generic_card N
  have hle : N ≤ (P ∪ Q).card := hqc ▸
    (Finset.card_le_card (show Q ⊆ P ∪ Q from Finset.subset_union_right))
  obtain ⟨S,hps,hsp,hs⟩ := Finset.exists_subsuperset_card_eq Finset.subset_union_left hc hle
  have hsq : InSquare S := by
    intro p h
    exact (Finset.mem_union.mp (hsp h)).elim (hp p) (hq.inSquare p)
  have hd := d_le_disp hsq
  rw [hs] at hd
  apply hd.trans
  obtain ⟨x,hx,_⟩ := positive_area S
  refine csSup_le ⟨x,hx⟩ ?_
  rintro _ ⟨l,r,b,t,hl,hlr,hr,hb,hbt,ht,hv,rfl⟩
  exact area_le_disp hl hlr hr hb hbt ht (fun p h => hv p (hps h))

theorem d_upper_of_count {N m n : ℕ} {u a : ℝ} (hm : 16 ≤ m) (hn : 0 < n)
    (hl : 3/2 ≤ u) (hu : u ≤ 8/5) (he : (n:ℝ)*u = (N:ℝ)+(m:ℝ)/8)
    (hc : L n u a < (N:ℝ)+(m:ℝ)/8-(m:ℝ)/4+2) :
    d N ≤ gamma/((N:ℝ)+(m:ℝ)/8) := by
  have h₁ : 0 < u := by linarith
  have h₂ : u ≤ phi := by linarith [phi_bounds.1]
  have hcard : (cloud n u a).card ≤ N := by
    have h₃ : (16:ℝ) ≤ m := by exact_mod_cast hm
    have h₄ : ((cloud n u a).card:ℝ) ≤ N := by linarith [cloud_card n h₁.le a]
    exact_mod_cast h₄
  rw [← he]
  exact (fill_bound (cloud_square hn h₁ h₂ a) hcard).trans (cloud_bound hn h₁ h₂ a)

theorem d_upper_of_shortage (h : Shortage) {N m : ℕ} (hm : 16 ≤ m)
    (hN : 10000*(q^m)^2 ≤ (N:ℝ)) : d N ≤ gamma/((N:ℝ)+(m:ℝ)/8) := by
  obtain ⟨n,u,a,hn,hl,hu,he,hc⟩ := h m ((N:ℝ)+(m:ℝ)/8) (by omega)
    (hN.trans (le_add_of_nonneg_right (by positivity)))
  exact d_upper_of_count hm hn hl hu he hc

theorem gap_of_shortage (h : Shortage) {N m : ℕ} (hm : 16 ≤ m)
    (hN : 10000*(q^m)^2 ≤ (N:ℝ)) :
    gamma*(m:ℝ)/(8*(N:ℝ)+(m:ℝ)) ≤ gamma - (N:ℝ)*d N := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h₁ : 0 < (N:ℝ)+(m:ℝ)/8 := by positivity
  have h₂ : 0 < 8*(N:ℝ)+(m:ℝ) := by positivity
  calc
    _ = gamma - (N:ℝ)*(gamma/((N:ℝ)+(m:ℝ)/8)) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left
      (d_upper_of_shortage h hm hN) (Nat.cast_nonneg _)) gamma

end Golden.Reverse
end
end PartSweepReverse

/- Golden.Reverse -/
section PartReverse
noncomputable section
open Real
namespace Golden.Reverse

theorem shortage : Shortage := shortage_of choice_bound long_bound

theorem lower {N m : ℕ} (hm : 16 ≤ m) (hN : 10000*(q^m)^2 ≤ (N:ℝ)) :
    gamma*(m:ℝ)/(8*(N:ℝ)+(m:ℝ)) ≤ gamma - (N:ℝ)*d N :=
  gap_of_shortage shortage hm hN

end Golden.Reverse
end
end PartReverse

/- Golden.SweepLog -/
section PartSweepLog
/-! A uniform logarithmic lower bound for the gap. The constant is
deliberately loose so that floor and threshold losses are explicit. -/

noncomputable section
open Real
namespace Golden.Reverse

theorem log_gap : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * Real.log N / (N:ℝ) ≤ gamma - (N:ℝ)*d N := by
  let K := 1 + log 10000 + 2 * log q
  have hq := log_pos (show 1 < q by linarith [q_lo])
  have hl := log_pos (show (1:ℝ) < 10000 by norm_num)
  have hK : 1 ≤ K := by unfold K; linarith
  have hk : 0 < K := by linarith
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (exp (16*K))
  refine ⟨1/(18*K),by positivity,N₀,?_⟩
  intro N hN
  have hb : exp (16*K) < (N:ℝ) := h₀.trans_le (Nat.cast_le.mpr hN)
  have hn : 0 < (N:ℝ) := (exp_pos _).trans hb
  have hlog : 16*K ≤ log N := (le_log_iff_exp_le hn).mpr hb.le
  let m := ⌊log N / K⌋₊
  have h₁ : log N < ((m:ℝ)+1)*K :=
    (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one _)
  have hm : 16 ≤ m := by
    by_contra! hlt
    have hle : (m:ℝ)+1 ≤ 16 := by exact_mod_cast hlt
    exact hlog.not_gt (h₁.trans_le (mul_le_mul_of_nonneg_right hle hk.le))
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm₀ : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have h₂ : (m:ℝ)*K ≤ log N := (le_div_iff₀ hk).mp
    (Nat.floor_le (div_nonneg (by linarith) hk.le))
  have hmn : (m:ℝ) ≤ N := (le_mul_of_one_le_right hm₀ hK).trans
    (h₂.trans (log_le_self hn.le))
  have hscale : 10000*(q^m)^2 ≤ (N:ℝ) := by
    have hp := pow_pos q_pos m
    rw [← log_le_log_iff (by positivity) hn, log_mul (by norm_num) (by positivity),
      log_pow, log_pow]
    push_cast
    apply le_trans _ h₂
    unfold K
    linarith only [hm₀, le_mul_of_one_le_left hl.le hm₁]
  have happrox : 1/(18*K) * log N ≤ (m:ℝ)/9 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 18*K)]
    linarith only [h₁,le_mul_of_one_le_left hk.le hm₁]
  calc
    _ ≤ ((m:ℝ)/9) / (N:ℝ) := div_le_div_of_nonneg_right happrox hn.le
    _ = (m:ℝ)/(9*(N:ℝ)) := div_div _ _ _
    _ ≤ (m:ℝ)/(8*(N:ℝ)+(m:ℝ)) := div_le_div_of_nonneg_left hm₀ (by positivity) (by linarith)
    _ ≤ gamma*(m:ℝ)/(8*(N:ℝ)+(m:ℝ)) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left hm₀ gamma_bounds.1.le) (by positivity)
    _ ≤ _ := lower hm hscale

end Golden.Reverse
end
end PartSweepLog
