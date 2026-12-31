import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section

namespace Golden

abbrev Pt := ℝ × ℝ

def InSquare (P : Finset Pt) : Prop :=
  ∀ z ∈ P, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1

def Generic (P : Finset Pt) : Prop :=
  (∀ z ∈ P, 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1) ∧
  (∀ z ∈ P, ∀ z' ∈ P, z.1 = z'.1 → z = z') ∧
  (∀ z ∈ P, ∀ z' ∈ P, z.2 = z'.2 → z = z')

def Vacant (P : Finset Pt) (l r b t : ℝ) : Prop :=
  ∀ z ∈ P, l < z.1 → z.1 < r → b < z.2 → z.2 < t → False

def areas (P : Finset Pt) : Set ℝ :=
  {a | ∃ l r b t : ℝ, 0 ≤ l ∧ l < r ∧ r ≤ 1 ∧ 0 ≤ b ∧ b < t ∧ t ≤ 1 ∧
       Vacant P l r b t ∧ a = (r - l) * (t - b)}

def disp (P : Finset Pt) : ℝ := sSup (areas P)

def d (N : ℕ) : ℝ :=
  sInf {a | ∃ P : Finset Pt, InSquare P ∧ P.card = N ∧ a = disp P}


def gamma : ℝ := 1 + 2 / Real.sqrt 5

def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The integer witness k gives the exponent 1/k. Any positive power
bound implies one of this form on increasing k. -/
def PowerClaim : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    0 ≤ gamma - (N : ℝ) * d N ∧ (N : ℝ) * (gamma - (N : ℝ) * d N)^k ≤ C

/-! Support formulation of the random-centre question.
The test maps are continuous compactly supported functions on the plane.
The target is a functional on these tests, so the same location counted twice
contributes twice. Neighbourhoods use finitely many tests simultaneously. -/

def distMax (p q : Pt) : ℝ := max |p.1 - q.1| |p.2 - q.2|

def Test (f : Pt → ℝ) : Prop :=
  (∀ p : Pt, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ q : Pt, distMax p q < δ → |f p - f q| < ε) ∧
  (∃ R : ℝ, 0 < R ∧ ∀ p : Pt, R < distMax p (0, 0) → f p = 0)

/-- A positive uniform mass lower bound, using countable open-rectangle
covers. The strict bound below can always be reduced by a factor of two. -/
def Thick (S : Set Pt) (c : ℝ) : Prop :=
  ∀ l r b t : ℕ → ℝ,
    (∀ i, l i < r i ∧ b i < t i) →
    (∀ z ∈ S, ∃ i, l i < z.1 ∧ z.1 < r i ∧ b i < z.2 ∧ z.2 < t i) →
    ∃ m : ℕ, c < ∑ i ∈ Finset.range m, (r i - l i) * (t i - b i)

def sample (P : Finset Pt) (z : Pt) (f : Pt → ℝ) : ℝ :=
  ∑ p ∈ P, f (Real.sqrt P.card * (p.1 - z.1), Real.sqrt P.card * (p.2 - z.2))

def LocalSupport (P : ℕ → Finset Pt) (L : (Pt → ℝ) → ℝ) : Prop :=
  ∀ F : Finset (Pt → ℝ), (∀ f ∈ F, Test f) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ j₀ : ℕ, ∃ j ≥ j₀,
      Thick {z | (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) ∧
        ∀ f ∈ F, |sample (P j) z f - L f| < ε} c

def goldenPoint (u : Pt) (s : ℝ) (i : ℤ × ℤ) : Pt :=
  (u.1 + s * (i.1 + (i.2 : ℝ) * phi),
   u.2 + (i.1 + (i.2 : ℝ) * (1 - phi)) / (s * Real.sqrt 5))

def GoldenLawSupport (L : (Pt → ℝ) → ℝ) : Prop :=
  ∃ u : Pt, ∃ s : ℝ, 0 < s ∧ ∀ f : Pt → ℝ, Test f →
    ∃ I : Finset (ℤ × ℤ), (∀ i, i ∉ I → f (goldenPoint u s i) = 0) ∧
      L f = ∑ i ∈ I, f (goldenPoint u s i)

/-- Every support point of every subsequential law is a translated,
area-normalized, diagonally rescaled golden lattice. The parameters may
depend on that support point. The size of the configuration may run
through arbitrary subsequences tending to infinity. -/
def LocalClaim : Prop :=
  ∀ P : ℕ → Finset Pt, (∀ j, InSquare (P j)) →
    (∀ m : ℕ, ∃ j₀ : ℕ, ∀ j ≥ j₀, m ≤ (P j).card) →
    (∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j ≥ j₀,
      |((P j).card : ℝ) * disp (P j) - gamma| < ε) →
    ∀ L : (Pt → ℝ) → ℝ, LocalSupport P L → GoldenLawSupport L

end Golden
