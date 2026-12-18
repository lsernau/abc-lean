import Definitions.Size.Polynomial
import Definitions.Variety.WeilFunction

/-!
# Varieties, divisors and Weil functions given by equations of bounded size

The constants in the explicit form of Vojta's inequality (`Theorems.vojta_explicit`) see a smooth
proper variety `V` over a number field and its divisors `K`, `D`, `A` only through one integer `g`,
the size of a *presentation*: finitely many rational functions `f` that describe them, each with
`H(f, τ) = 0` for a fixed transcendence basis `τ` and a nonzero integer polynomial `H` of total
degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. The integer `g` need not bound the degree of the
base field. The constants see the Weil functions only through one integer `N`, a *modulus* (no
relation to class field theory), which makes the `O(1)` in their definition explicit.

Example: `ℙ¹` over `ℚ` with `K = -2 ∞`, `D = 0 + 1 + ∞`, `A = ∞` and `τ = x`. The charts have the
coordinates `x` and `1 / x`, the equations of `D` are `x (x - 1)` and `(x - 1) / x ^ 2`, the
sections of `A` are `1` and `x`, and `g = 3` will do. For `e ≥ 1` the exceptional set of size `e`
consists of `∞` and the roots of the nonzero integer polynomials of size at most `e`.
-/

open NumberField Size
open AlgebraicGeometry.Scheme (IsUnitAt)

noncomputable section

namespace SmoothProperVariety

variable {k : Type} [Field k] [NumberField k] (V : SmoothProperVariety k)

/-- The function field contains `k`, so it is an algebra over `ℚ`. -/
instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

/-- A cover of `V` by `q + 1` affine charts with `s` coordinates each, and a transcendence basis
of the function field chosen among the coordinates of the first chart. -/
structure Atlas (q s : ℕ) where
  /-- The charts. -/
  U : Fin (q + 1) → V.X.affineOpens
  /-- The coordinates of each chart. -/
  t : Fin (q + 1) → Fin s → V.K
  /-- The indices of the members of the transcendence basis. -/
  base : Fin V.dim → Fin s
  /-- The charts cover `V`. -/
  covers : ∀ x, ∃ i, x ∈ (U i).1
  /-- The `t i` are affine coordinates on the chart `i`. -/
  coordinates : ∀ i, IsCoordinates (U i) (t i)
  /-- The chosen `dim V` coordinates are algebraically independent over `ℚ`, or equally over `k`. -/
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

namespace Atlas

variable (𝒜 : V.Atlas q s)

/-- The transcendence basis of the function field that comes with the atlas. -/
def τ : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

/-- The atlas has size at most `g`: `q + s ≤ g`, and each coordinate satisfies with `τ` a nonzero
integer polynomial of size at most `g`. -/
def SizeLE (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, IsAlgebraicOfSize g 𝒜.τ (𝒜.t i j)

/-- The function `f` is an equation of `D` on the chart `i`, and satisfies with `τ` a nonzero
integer polynomial of size at most `g`. -/
def IsEquationOfSize (g : ℕ) (D : V.Divisor) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.IsEquationOn (𝒜.U i) f ∧ IsAlgebraicOfSize g 𝒜.τ f

/-- The integer `N` is a *modulus* of the local height `l` for the bound `M`: off `D`, at the
points of a chart `i` and the places `w` where the coordinates are at most `max (‖M‖_w, ‖M‖_w⁻¹)`,
the value of `l` is within `|log ‖N‖_w|` of `-log ‖f i‖_w`. In use `f i` is an equation of `D` on
the chart. A bound for the coordinates is needed, as the difference may be unbounded near the
boundary of the chart; at a prime that does not divide `M` it says that they are integral. For
`log max (1, ‖x‖_w)` on `ℙ¹`, with the equations `1` and `1 / x` of `∞`, `N = M` serves. -/
def HasModulus (D : V.Divisor) (f : Fin (q + 1) → V.K) (l : V.LocalHeight) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F)
    (i : Fin (q + 1)), P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.support →
      (∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound M) →
        |l F P w + Real.log (w.norm (P.value (f i)))| ≤ Real.log (w.bound N)

end Atlas

/-- The sections `σ₀ ≠ 0, σ₁, …, σₙ` of `m A`, for `m > 0` and `n = dim V`, have algebraically
independent ratios `σᵢ / σ₀`: they give a dominant rational map to `ℙⁿ`, which shows that `A` is
big. -/
def Divisor.IsBigBy (A : V.Divisor) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.IsSection m (σ l)) ∧
    AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0

/-- A presentation of size at most `g` of `V` with a canonical divisor `K`, a divisor `D` and a big
divisor `A`: an atlas, local equations, a top form that shows `K` to be canonical and sections that
show `A` to be big, all algebraic of size at most `g` over the transcendence basis `τ`. -/
structure Presentation (K D A : V.Divisor) (g : ℕ) where
  /-- There are `q + 1` charts. -/
  q : ℕ
  /-- The number of coordinates on each chart. -/
  s : ℕ
  /-- The charts, their coordinates and the transcendence basis `τ`. -/
  atlas : V.Atlas q s
  /-- The coefficient of a top form `φ dτ₁ ∧ ⋯ ∧ dτₙ` with divisor `K`. -/
  φ : V.K
  /-- The equations of `K` on the charts. -/
  κ : Fin (q + 1) → V.K
  /-- The equations of `D` on the charts. -/
  h : Fin (q + 1) → V.K
  /-- The equations of `A` on the charts. -/
  a : Fin (q + 1) → V.K
  /-- The multiple of `A` whose sections are given. -/
  m : ℕ
  /-- Sections of `m A` with algebraically independent ratios. -/
  σ : Fin (V.dim + 1) → V.K
  /-- No chart is empty; this is automatic unless `dim V = 0`. -/
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  /-- The atlas has size at most `g`. -/
  size : atlas.SizeLE g
  /-- `K` is the divisor of `φ dτ`, and `φ` has size at most `g`. -/
  form : K.IsDivisorOf (φ • FunctionField.topWedge k atlas.τ) ∧ IsAlgebraicOfSize g atlas.τ φ
  /-- `κ i`, `h i`, `a i` are equations of size at most `g` on the chart `i`. -/
  equations : ∀ i, atlas.IsEquationOfSize g K i (κ i) ∧
    atlas.IsEquationOfSize g D i (h i) ∧ atlas.IsEquationOfSize g A i (a i)
  /-- The sections show that `A` is big; `m` and their sizes are at most `g`. -/
  sections : A.IsBigBy m σ ∧ m ≤ g ∧ ∀ l, IsAlgebraicOfSize g atlas.τ (σ l)

/-- The exceptional set of size `e`, a proper closed subset of `V`: the supports of `K`, `D` and
`A`, the complements of the charts, and the zeros and poles of the nonzero integer polynomials of
size at most `e` in `τ`. -/
def Presentation.exceptional {K D A : V.Divisor} {g : ℕ} (Δ : Presentation K D A g) (e : ℕ) :
    Set V.X :=
  K.support ∪ D.support ∪ A.support ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ,
      H ≠ 0 ∧ PolySizeLE e H ∧ ¬ IsUnitAt x (MvPolynomial.aeval Δ.atlas.τ H)})

end SmoothProperVariety
