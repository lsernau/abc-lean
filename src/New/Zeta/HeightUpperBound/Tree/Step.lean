import Lib.Polynomial.ProjectiveLine.FourNodes
import New.Zeta.HeightUpperBound.Tree.FamilyFibre

/-!
# One Harder–Narasimhan step on four linear forms

This file defines the operation that is iterated, in the upper bound for heights behind the
Castelnuovo–Severi inequality for primes, to construct points whose height can be bounded (plan in
`Tree.Defs`). The points lie in the filtration cone of a number field `L ∋ √-1`, a CAT(0) cone of
limits of filtrations, where `x ∔ y` is twice the midpoint. A random variable `Z` on finitely many
sites has a point `𝓘(Z)` of squared norm its entropy, and a *family* `y` assigns a point `y(D)` to
each uniform `D`. Let `X, Y` be uniform vectors with entries in `[0, q)`, and `r ≥ 0`. Give the
trivial bundle on `ℙ¹` the parabolic weights `r 𝓘(X), r 𝓘(X + Y), r 𝓘(X - Y), r 𝓘(Y)` plus halves of
`y(X), y(Y), y(X), y(Y)` at `0, 1, -1, ∞`. Main result: the fibre at `√-1` of the Harder–Narasimhan
filtration, taken in the unit `ϖ` (`FamilyFibre`), has the form `y' ∔ 2 r 𝓘(X, Y)`
(`fibre_markedPointFamily`); `y'` is the *step* of `y`
(`step`). Idea: for `X, Y` uniform modulo `2 ^ k` and `y = 0` the fibre is `2 r 𝓘(X, Y)`
(`fibre_linearForms`), since a common summand makes the four weights equal in pairs; and fibres are
monotone for the order `LeAlong` of families, so the case of integers follows
(`exists_leAlong_fibre`). `Wall` uses the notion `IsSemistable`, and `Defs` iterates the step.
-/

open Function Discrete CatZeroCone ModP ParabolicBundle LimitBundleFiltration
open CenteredFamily LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

/-! ### Semistable weights -/

section Semistable

variable {K ι : Type} [Field K] [Infinite K] [Fintype ι] {M : RankModule K} {X : Type*}
  [CatZeroCone X] [WeightCone K M X] {m : X} {ν : ι ↪ OnePoint K} {x : ι → X} {w : ι → ℝ≥0}

variable (m ν x w) in
/-- Semistability of a parabolic bundle with weighted lines. The model is a plane with lines in it:
`x v` is the filtration with the jump one on a line, and `m` has the jump one on the whole plane.
The weights `w v • x v`, placed at the points `ν v` of `ℙ¹`, are *semistable* if their
Harder–Narasimhan filtration is the constant filtration `c • m`, where the slope `c` is half the sum
of the numbers `w v`. -/
def IsSemistable : Prop := hnFiltration ν (w • x) = const (((∑ v, w v) / 2) • m)

/-- Weights that are combinations of two points `y`, `z` are semistable for the plane `y ∔ z`, if
each of the two points gets half of the total weight. -/
theorem isSemistable_of_eq_smul_coneAdd_smul {y z : X} {α β : ι → ℝ≥0}
    (data : ∀ v, w v • x v = α v • y ∔ β v • z)
    (hα : ∑ v, α v = (∑ v, w v) / 2) (hβ : ∑ v, β v = (∑ v, w v) / 2) :
    IsSemistable (y ∔ z) ν x w := by
  rw [IsSemistable, Pi.smul_def', funext data, hnFiltration_smul_coneAdd_smul, hα, hβ, smul_coneAdd]

variable (half : ∀ v, ⟪x v, m⟫ = ‖m‖ ^ 2 / 2)
include half

/-- If each `x v` has the inner product `‖m‖² / 2` with `m`, then the inner products of the points
`w v • x v` with a multiple of `m` add up to that of `(∑ w v / 2) • m`. -/
theorem sum_inner_eq (c : ℝ≥0) :
    ∑ v, ⟪w v • x v, c • m⟫ = ⟪((∑ v, w v) / 2) • m, c • m⟫ := by
  simp [inner_smul_smul, half, inner_self, ← Finset.sum_mul]
  ring

/-- Let each `x v` have the inner product `‖m‖² / 2` with `m`. Adding `c v • m` to semistable
weights leaves the Harder–Narasimhan filtration constant and raises the slope by `∑ c v`. -/
theorem IsSemistable.coneAdd (start : IsSemistable m ν x w) (c : ι → ℝ≥0) :
    hnFiltration ν (fun v => w v • x v ∔ c v • m) = const (((∑ v, w v) / 2 + ∑ v, c v) • m) := by
  rw [← smul_coneAdd_smul]
  exact hnFiltration_coneAdd_smul_eq_const ν start
    (by simpa only [one_smul] using! (sum_inner_eq half 1).ge) c

/-- Let each `x v` have the inner product `‖m‖² / 2` with `m`. If the numbers `w v` are semistable
weights for the points `x v ∔ n` and `m ∔ 2 n`, they are so for `x v` and `m`. -/
theorem IsSemistable.of_coneAdd {n : X}
    (beside : IsSemistable (m ∔ (2 : ℝ≥0) • n) ν (x · ∔ n) w) : IsSemistable m ν x w := by
  refine hnFiltration_eq_const_of_coneAdd_smul ν (a := w) (n := n) ?_
    ((sum_inner_eq half _).trans (inner_self _)).ge
  simpa [IsSemistable, smul_coneAdd, smul_smul, Pi.smul_def'] using beside

end Semistable

/-! ### The four lines -/

variable {κ R : Type} [AddCommGroup R]

/-- The four linear forms `X`, `X + Y`, `X - Y`, `Y` on pairs of vectors `Sum.elim X Y`, called
*lines* in comments (they are not line subbundles). The indices `v` are those of the marked
points `0, 1, -1, ∞` (`none` for `∞`); the line is `X + s Y` at a finite marked point `s`. In
comments `X` is the first vector; in the code below `X` is the cone. -/
def linearForm (v : Option (Fin 3)) : (κ ⊕ κ → R) →+ κ → R where
  toFun Z k := v.elim (Z (.inr k)) ![Z (.inl k), Z (.inl k) + Z (.inr k), Z (.inl k) - Z (.inr k)]
  map_zero' := by fin_cases v <;> simp [Pi.zero_def]
  map_add' Z Z' := by fin_cases v <;> simp [Pi.add_def, add_add_add_comm, add_sub_add_comm]

/-- The line `Y` and any other of the four lines are coordinates for the pairs `(X, Y)`. -/
theorem bijective_linearForms (i : Fin 3) :
    Bijective fun Z : κ ⊕ κ → R => (linearForm none Z, linearForm i Z) := by
  refine bijective_iff_has_inverse.2
    ⟨fun p => Sum.elim (p.2 - linearForm i (Sum.elim 0 p.1)) p.1, fun Z => ?_, fun p => ?_⟩ <;>
  fin_cases i <;> simp [linearForm, funext_iff]

/-- Each of the four lines is balanced: it takes uniform pairs to uniform vectors. -/
theorem isBalanced_linearForm (v : Option (Fin 3)) :
    IsBalanced (linearForm v : (κ ⊕ κ → R) →+ _) := by
  cases v
  · exact isBalanced_fst.comp (.of_bijective (bijective_linearForms 0))
  · exact isBalanced_snd.comp (.of_bijective (bijective_linearForms _))

/-- The vector `X, Y, X, Y` assigned to the marked point `v = 0, 1, -1, ∞` (`some 0, some 1, some 2,
none`). The value is an index for `linearForm`: `some 0` is the form `X` and `none` the form `Y`.
In `step` half the value of the given family at this vector is added to the weight at `v`, so that
each vector enters with the total factor one. -/
def partner (v : Option (Fin 3)) : Option (Fin 3) := v.elim none ![some 0, none, some 0]

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The linear forms `linearForm v` commute with reduction modulo `q`. -/
theorem linearForm_comp_cubeMod {q : ℕ} (v) :
    linearForm v ∘ cubeMod (κ := κ ⊕ κ) q = cubeMod q ∘ linearForm v := by
  ext Z k
  fin_cases v <;> simp [linearForm, coordMod]

/-- The family `Z ↦ 𝓘(linearForm v Z)` of points of squared norm the entropy of the form. -/
local notation "𝓘" v:max => infoComp _ (linearForm v)

/-! ### A summand that makes the lines modulo `2 ^ k` equal in pairs -/

section Cone

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {G : Type} [Fintype G] [AddCommGroup G]

/-- A point `n` whose addition makes `𝓘(V + g E)` and `𝓘(V)` equal; it is applied to the forms
`V + U` and `U + 2 V` below. Here `𝓘(Z)` is the point of squared norm the entropy of `Z` (the family
`𝓘` is written `1`), `g : G → G` is any map, and `(V, E) : Δ → G × G` is a bijection, so that `V`
and `E` are independent and uniform. Let `A`, `R` be families on `G`: `A` assigns a point `A(V)` to
each uniform variable `V`. The hypothesis `linear : A ≤ A` says `A(V + E) ∔ A(E) = A(V) ∔ A(E)`
(the order is not reflexive); it holds for `A(V) = 𝓘(χ V)` if `χ` is additive, hence its name. The
hypothesis `le` says `x(V + g E) ∔ R(E) = x(V) ∔ R(E)` for `x = 𝓘 ∔ A`. Then
`𝓘(V + g E) ∔ n = 𝓘(V) ∔ n` for `n = A(V) ∔ R(E)`. -/
theorem infoComp_add_coneAdd {Δ : Type} [Fintype Δ] [Nonempty Δ] {V E : Δ → G}
    (both : Bijective fun d => (V d, E d)) {g : G → G} {A R : CenteredFamily X G} (linear : A ≤ A)
    (le : LeAlong g (1 ∔ A) R) : letI n := (A.prod R).comap _ (.of_bijective both)
    infoComp X (V + g ∘ E) ∔ n = infoComp X V ∔ n := by
  -- On `G × G`, `x.prod y` is `x(V) ∔ y(E)` and `x ⊗[g] y` is `x(V + g E) ∔ y(E)`. The family `R`
  -- cancels the shift in `𝓘 ∔ A`, hence also in `A ≤ 𝓘 ∔ A`.
  have hides : A ⊗[g] R = A.prod R :=
    leAlong_iff_comap_shear_prod_eq.1 (.of_le_left (linear.coneAdd_left 1) le)
  have on_pairs := calc 1 ⊗[g] 0 ∔ A.prod R
    _ = (1 ∔ A) ⊗[g] R := by rw [← hides, ← comap_add, prod_add_prod, zero_coneAdd]
    _ = prod 1 0 ∔ A.prod R := by
        rw [leAlong_iff_comap_shear_prod_eq.1 le, prod_add_prod, zero_coneAdd]
  -- Pull back along the coordinates: `1 ⊗[g] 0` gives `𝓘(V + g E)` and `prod 1 0` gives `𝓘(V)`.
  simpa [prod.eq_1 1, one_comap, infoComp_comap] using!
    congr(comap $on_pairs _ (.of_bijective both))

/-- A family `A` whose addition cancels the translation by `2 D`; it is used to compare the forms
`X + Y` and `X - Y`, which differ by `2 Y`. Below `E`, `D` are independent uniform variables in `G`,
and `x ≤ y` means `x(E + D) ∔ y(D) = x(E) ∔ y(D)`, a relation that is not reflexive. Let `x ≤ x`,
let `x` be `≤` some multiple of `𝓘` (`IsSelfAbsorbing`), and let `x(E + 2 ^ k D) = x(E)`; an example
is `x = 2 𝓘` if `2 ^ k G = 0`. Then there is a family `A` with `A ≤ A` and
`z(E + 2 D) ∔ A(D) = z(E) ∔ A(D)` for `z = x ∔ A` (`LeAlong`). One takes `A = y₁ ∔ (y₂ ∔ ⋯)`, where
`y₁` is the restriction of `x` along doubling, `y₂` that of `y₁`, and so on: adding `y₁(D)` cancels
the translation in `x(E)`, and adding `y₂(D)` that in `y₁(E)`. -/
theorem exists_leAlong_two_nsmul {k : ℕ} (x : CenteredFamily X G) [x.IsSelfAbsorbing]
    (fixed : LeAlong (2 ^ k • ·) x (0 : CenteredFamily X G)) :
    ∃ A : CenteredFamily X G, A ≤ A ∧ LeAlong (2 • ·) (x ∔ A) A := by
  induction k generalizing x with
  | zero =>
    exact ⟨0, .zero_left, by simpa [Pi.add_def, two_nsmul] using fixed.add fixed⟩
  | succ k ih =>
    -- The restriction `y` is not moved by `2 ^ k D`. Add it to the family `A` of `y`.
    let y := x.restrict (nsmulAddMonoidHom 2 : G →+ G)
    obtain ⟨A, linear, le⟩ :=
      ih y (restrict_leAlong_iff.2 (fixed.congr (by simp [pow_succ, mul_nsmul])))
    have double : LeAlong (2 • ·) x y := leAlong_joinAlong_left
    exact ⟨y ∔ A, IsSelfAbsorbing.le_self.leAlong_coneAdd linear, double.leAlong_coneAdd le⟩

/-- **One summand makes the four linear forms equal in pairs.** Let `𝓘(Z)` be the point of the cone
of squared norm the entropy of `Z`, and let `X, Y` be independent uniform vectors modulo `2 ^ k`.
There is a family `n` whose sums with `𝓘(X), 𝓘(X + Y), 𝓘(X - Y), 𝓘(Y)` (the forms `linearForm v`)
are `x, y, y, x`, where `x ∔ y = 𝓘(X, Y) ∔ 2 n`; the family `1` is `𝓘(X, Y)`. This reduces the
semistability of the four forms to a statement about the two points `x` and `y`. -/
theorem exists_infoComp_linearForm_coneAdd_eq (k : ℕ) :
    ∃ n : CenteredFamily X (κ ⊕ κ → ZMod (2 ^ k)), 𝓘 (some 0) ∔ n = 𝓘 none ∔ n ∧
      𝓘 (some 1) ∔ n = 𝓘 (some 2) ∔ n ∧
      𝓘 none ∔ n ∔ (𝓘 (some 2) ∔ n) = 1 ∔ (2 : ℝ≥0) • n := by
  -- Take `n = A(V) ∔ (𝓘 ∔ A)(U)`, where `A` cancels the shift by `2 V` in `𝓘 ∔ (𝓘 ∔ A) = 2 𝓘 ∔ A`.
  let G := κ → ZMod (2 ^ k)
  have twice (x z : CenteredFamily X G) : x ∔ z ∔ z = x ∔ (2 : ℝ≥0) • z := by
    simpa [one_add_one_eq_two] using coneAdd_smul_coneAdd_smul x z 1 1
  obtain ⟨A, linear, le⟩ := exists_leAlong_two_nsmul (k := k) ((2 : ℝ≥0) • 1 : CenteredFamily X G)
    (LeAlong.zero.congr fun d => by ext; simp [G, -Nat.cast_pow])
  replace le : LeAlong (2 • ·) (1 ∔ (1 ∔ A)) A := by
    rwa [coneAdd_comm, ← twice, coneAdd_comm, coneAdd_comm A] at le
  have once : 1 ∔ A ≤ 1 ∔ A := one_le_one.leAlong_coneAdd linear
  -- The lines `V = Y` and `U = X - Y` are coordinates; `sum x y` is the family `x(V) ∔ y(U)`.
  let V : _ → G := linearForm (κ := κ) none
  let U : _ → G := linearForm (κ := κ) (some 2)
  have coordinates : Bijective fun Z => (V Z, U Z) := bijective_linearForms 2
  let sum (x y : CenteredFamily X G) := (x.prod y).comap _ (.of_bijective coordinates)
  let n := sum A (1 ∔ A)
  refine ⟨n, ?_, ?_, ?_⟩
  · -- The line `X` is `V` shifted by `U`.
    have shift : ⇑(linearForm (some 0)) = V + id ∘ U := by
      ext
      simp [U, V, linearForm]
    rw [shift]
    exact infoComp_add_coneAdd coordinates linear once
  · -- The line `X + Y` is `U` shifted by `2 V`. Read `n` as `(𝓘 ∔ A)(U) ∔ A(V)`.
    have shift : ⇑(linearForm (some 1)) = U + (2 • ·) ∘ V := by
      ext
      simp [U, V, G, linearForm, two_mul]
    have swapped := Prod.swap_bijective.comp coordinates
    have n_eq : n = ((1 ∔ A).prod A).comap _ (.of_bijective swapped) := by
      simpa only [n, sum, prod, comap_add, comap_comap] using! coneAdd_comm ..
    rw [shift, n_eq]
    exact infoComp_add_coneAdd swapped once le
  · -- Write all terms as sums `x(V) ∔ y(U)`, which add componentwise.
    have on_V : 𝓘 none = sum 1 0 := by simp [sum, prod, one_comap, infoComp_comap, comp_def, V]
    have on_U : 𝓘 (some 2) = sum 0 1 := by simp [sum, prod, one_comap, infoComp_comap, comp_def, U]
    have whole : sum 1 1 = 1 := by simp only [sum, one_prod_one, comap_one _ coordinates]
    rw [on_V, on_U, ← whole]
    simp only [n, sum, ← comap_add, ← comap_smul, prod_add_prod, smul_prod, zero_coneAdd,
      coneAdd_comm (1 ∔ A) (1 ∔ (1 ∔ A)), twice]

end Cone

/-! ### The step -/

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Δ : Type} [Fintype Δ]
  [Nonempty Δ]

/-- The parabolic weight at the marked point `v` in a step of weight `r`: `r` times the information
point `𝓘` of the linear form `linearForm v` (one of `X, X + Y, X - Y, Y`) on the pairs `Z = (X, Y)`,
plus half of `y v`. -/
abbrev markedPointFamily (r : ℝ≥0) (Z : Δ → κ ⊕ κ → ℤ)
    (y : Option (Fin 3) → CenteredFamily X Δ) (v : Option (Fin 3)) : CenteredFamily X Δ :=
  r • infoComp X (linearForm v ∘ Z) ∔ (2⁻¹ : ℝ≥0) • y v

namespace HeightBoundParameters

variable (S : HeightBoundParameters L) (r : ℝ≥0) {Z : Δ → κ ⊕ κ → ℤ}
  (y : Option (Fin 3) → CenteredFamily X Δ)

/-- **The fibre for the four linear forms is `2 r 𝓘(X, Y)`.** Let `X, Y` be independent uniform
vectors modulo `2 ^ k`, and let `𝓘(Z)` be the point of the cone of squared norm the entropy of `Z`.
The Harder–Narasimhan fibre at `√-1` (`HeightBoundParameters.fibre`) of `r` times
`𝓘(X), 𝓘(X + Y), 𝓘(X - Y), 𝓘(Y)` at `0, 1, -1, ∞` is `2 r 𝓘(X, Y)`, written `(2 * r) • 1`. This is
why a step subtracts `2 r 𝓘`. The modulus is a power of two because `X + Y` and `X - Y` differ by
`2 Y`, and doubling is then nilpotent. -/
theorem fibre_linearForms (k : ℕ) : S.fibre (fun v => r • 𝓘 v) =
    ((2 * r) • 1 : CenteredFamily X (κ ⊕ κ → ZMod (2 ^ k))) := by
  -- The weights carry the factor `c = ϖ r`. With `c n` added, they are `c x` at `0, ∞` and `c y` at
  -- `1, -1`. They are multiples of two points, so their filtration is their sum.
  obtain ⟨n, at_zero, at_one, sum_eq⟩ := exists_infoComp_linearForm_coneAdd_eq (X := X) (κ := κ) k
  set x := 𝓘 none ∔ n
  set y := 𝓘 (some 2) ∔ n
  -- The three facts read `𝓘(X) ∔ n = x`, `𝓘(X + Y) ∔ n = y` and `x ∔ y = 𝓘(X, Y) ∔ 2 n`.
  let c := S.ϖ * r
  have weights (v) : c • (𝓘 v ∔ n) = onAxes c 0 v • x ∔ onAxes 0 c v • y := by
    fin_cases v <;> simp [at_zero, at_one, x, y]
  have slope : (∑ _ : Option (Fin 3), c) / 2 = 2 * c := by
    simp
    ring
  have beside : IsSemistable (x ∔ y) (fourMarkedPoints L) (𝓘 · ∔ n) fun _ => c := by
    refine isSemistable_of_eq_smul_coneAdd_smul weights ?_ ?_ <;> rw [slope] <;>
      simp [Fin.sum_univ_three, two_mul]
  -- The summand `n` may be removed, as each line is uniform and has half the entropy of the pair.
  let m : CenteredFamily X (κ ⊕ κ → ZMod (2 ^ k)) := 1
  have half (v) : ⟪𝓘 v, m⟫ = ‖m‖ ^ 2 / 2 := by
    simp [m, inner_infoComp_one, norm_infoComp_sq,
      (isBalanced_linearForm _).entropy_eq, norm_one_sq]
    ring
  have semistable : IsSemistable m (fourMarkedPoints L) (𝓘 ·) fun _ => c :=
    .of_coneAdd half (sum_eq ▸ beside)
  rw [IsSemistable, slope] at semistable
  apply hnFibreInUnit_eq_of_eq_const
  simpa only [smul_smul, mul_left_comm S.ϖ] using! semistable

omit [Fintype κ] [DecidableEq κ] in
/-- **The order at one marked point.** Let `φ` on a group `Γ` and `Z` on `Δ` be pairs of integer
vectors, let `f : Δ → Γ`, and let the defect of additivity `φ(E + f D) - φ(E) - Z(D)` have entropy
at most `e²` (`HasSmallCarry`). If `π` determines the form of `Z` at `v` and `x v` lies below `u`
along `f` up to `δ` (`LeAlong`), then the weight at `v` lies below `r 𝓘(π) ∔ u / 2` up to
`2 r e + δ / 2`: the line costs two carries. -/
theorem _root_.HeightUpperBound.leAlong_markedPointFamily {Γ α : Type} [Fintype Γ] [AddCommGroup Γ]
    {φ : Γ → κ ⊕ κ → ℤ} {f} {e δ : ℝ} (adds : HasSmallCarry e φ f Z) {v} {π : Δ → α}
    (known : (linearForm v ∘ Z).FactorsThrough π) {x : Option (Fin 3) → _} {u}
    (below : LeAlong f (x v) u δ) :
    LeAlong f (markedPointFamily r φ x v) (r • infoComp X π ∔ (2⁻¹ : ℝ≥0) • u)
      (r * (2 * e) + (2⁻¹ : ℝ≥0) * δ) :=
  (((adds.comp _).leAlong_infoComp_of_factorsThrough known).smul_mul r).coneAdd (below.smul_mul _)

omit [Fintype κ] [DecidableEq κ] in
/-- The *mass* of the weight at a marked point, its inner product with the family `𝓘` (written `1`),
is `r` times the entropy of the form in `Z` plus half the mass of `y v`. -/
theorem _root_.HeightUpperBound.inner_markedPointFamily_one (v) : ⟪markedPointFamily r Z y v, 1⟫ =
    r * Finset.univ.entropy (linearForm v ∘ Z) + 2⁻¹ * ⟪y v, 1⟫ := by
  simp [inner_coneAdd_one, CatZeroCone.inner_smul_left, inner_infoComp_one, norm_infoComp_sq]

variable (Z) in
/-- **The fibre lies above `2 r 𝓘`.** Let `D` be uniform in `Δ`, let `𝓘` (written `1`) be the family
of points of squared norm the entropy, and let `h D` be the Harder–Narasimhan fibre of the weights
`markedPointFamily r Z y`. For some `k` the class `ψ D` modulo `2 ^ k` of the integer pair `Z D`
determines the pair, and `2 r 𝓘(E + ψ D) ∔ h D = 2 r 𝓘(E) ∔ h D` for `E` uniform modulo `2 ^ k` and
independent of `D` (`LeAlong`). This relation is what allows `2 r 𝓘(Z D)` to be subtracted from
`h D` (`LeAlong.exists_sub_infoComp`). -/
theorem exists_leAlong_fibre : ∃ k : ℕ, Z.FactorsThrough (cubeMod (2 ^ k) ∘ Z) ∧
    LeAlong (cubeMod (2 ^ k) ∘ Z) ((2 * r) • 1) (S.fibre (markedPointFamily r Z y)) := by
  obtain ⟨k, known⟩ := exists_factorsThrough_cubeMod Z
  refine ⟨k, known, ?_⟩
  set ψ := cubeMod (2 ^ k) ∘ Z
  -- A line in the classes is the class of the line in `Z`, so it lies below `𝓘` of the latter.
  have line (v) : LeAlong ψ (𝓘 v) (infoComp X (linearForm v ∘ Z)) := by
    rw [← one_comap (isBalanced_linearForm v)]
    exact (one_leAlong_infoComp (cubeMod (2 ^ k)) _).comap_left _ _
      (congrArg (· ∘ Z) (linearForm_comp_cubeMod v))
  have weight (v) : LeAlong ψ (r • 𝓘 v) (markedPointFamily r Z y v) :=
    ((line v).smul r).coneAdd_right _
  -- Fibres are monotone, and `2 r 𝓘` is the fibre for the lines of uniform classes.
  simpa [S.fibre_linearForms] using S.leAlong_fibre weight

variable {q : ℕ} [NeZero q] (x : CenteredFamily X (κ → ZMod q))

/-- For a family `x` on vectors modulo `q`, the family on pairs `(X, Y)` given by
`x(X), x(Y), x(X), x(Y)` when the marked point `v` is `0, 1, -1, ∞`; the function `partner` chooses
`X` or `Y`. Half of it is a summand of the parabolic weight at `v` in `step`. -/
abbrev _root_.HeightUpperBound.onPartner (v : Option (Fin 3)) :
    CenteredFamily X (κ ⊕ κ → ZMod q) :=
  x.comap _ (isBalanced_linearForm (partner v))

/-- The fibre of the weights of a step (see `step`) is the sum of some family and `2 r 𝓘`. -/
theorem exists_coneAdd_eq_fibre :
    ∃ z, z ∔ (2 * r) • 1 = S.fibre (markedPointFamily r leastResidue (onPartner x)) :=
  have ⟨_, known, below⟩ := S.exists_leAlong_fibre r leastResidue (onPartner x)
  -- The fibre lies above `2 r 𝓘` along the classes, and these determine the pair.
  exists_coneAdd_smul_one_eq <| below.of_factorsThrough fun _ _ same =>
    boxRep_injective _ q (known same)

/-- The *step* of weight `r` takes a family `x` on `(ℤ/q)^κ` to a family on pairs `(X, Y)` of such
vectors; its iterates, with a clip after each step (`IsTree`), are the points whose height is
bounded. Represent `X, Y` by integers in
`[0, q)`. At `0, 1, -1, ∞` put `r` times the points `𝓘` (of squared norm the entropy `H`) of the
integer vectors `X, X + Y, X - Y, Y` plus halves of `x(X), x(Y), x(X), x(Y)` (`markedPointFamily`),
take the Harder–Narasimhan fibre at `√-1` in the unit `ϖ` (`HeightBoundParameters.fibre`), and
subtract `2 r 𝓘(X, Y)`. The difference is a chosen
solution of the equation `fibre_markedPointFamily`; uniqueness is not used. As the forms are taken
on integers and not on residues (`fibre_linearForms`), the step of zero is in general not zero: its
inner product with `𝓘` is `r (H(X + Y) + H(X - Y) - H(X) - H(Y))`, and the bracket tends to the
number of coordinates of `X` as `q → ∞`. -/
def step : CenteredFamily X (κ ⊕ κ → ZMod q) := (S.exists_coneAdd_eq_fibre r x).choose

/-- The Harder–Narasimhan fibre of the weights of a step is the step plus `2 r 𝓘(X, Y)`. -/
theorem fibre_markedPointFamily :
    S.fibre (markedPointFamily r leastResidue (onPartner x)) = S.step r x ∔ (2 * r) • 1 :=
  (S.exists_coneAdd_eq_fibre r x).choose_spec.symm

end HeightBoundParameters

end HeightUpperBound
