import Lib.Automorphic.Wronskian.CovariantWord
import Lib.Hermitian.Slice.Commutant
import New.Period.JetConditions.HeckeValues
import Lib.LinearAlgebra.Subspace.Tensor

/-!
# The number of conditions for vanishing to high order

This file defines the rank that the determinant method compares at the translates of two isogenous
points (see `JetConditions.Defs`), and bounds it from above. Let `X ⊂ 𝔤_ℝ` be the hermitian
symmetric domain of the datum `D`, `Ψ` a finite family of holomorphic functions on it, and `Ξ` a set
of points. The space `jetConditions` consists of the linear conditions for a combination of the
products `Ψ i (y) Ψ i' (y')` on `X × X` to vanish to order `j` in each variable at the points
`(ξ, ξ)`, `ξ ∈ Ξ`; its dimension for `Ξ = X` is `diagonalConditionCount`. For single functions the
count could not exceed their number; for products it can go on growing with `j` (`LowerBound`), up
to the square of that number.

A set `Ξ'` *forces vanishing* on `Ξ` if forms with zeros on `Ξ'` of an order proportional to their
weight vanish on `Ξ` (`ForcesVanishing`). Let the orbit of `Ξ'` under an arithmetic group force
vanishing on `Ξ`, and let the `Ψ i` be forms for it of one weight `w k`, `0 < k ≤ j`, where forms of
weight `w` embed the quotient. The main result says that then the conditions of order `j` on `Ξ` are
among those on `Ξ'` of a proportional order (`GeneratesForms.jetConditions_le_of_forcesVanishing`),
since covariant derivatives of forms are forms. A finite set imposes at most `j ^ (2 dim X)`
conditions per point. So a set imposes few conditions if it has a *test set*, a small finite set
whose translates force vanishing on it. The points that commute with a rational matrix of bounded
denominator, and at which its Hodge norm is at most that of the identity, have one
(`exists_forcesVanishing_isHodgeMatrix`).
-/

open Matrix Module Derivation Submodule

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The jet conditions: the span of the products of jets of order below `j` at one point of `Ξ`, one
for each member of `B`. A jet (`Ideal.jets`) is a vector `φ (Ψ i)`, for a combination `φ` of
derivatives at the point. For `B = Bool` these are the linear conditions on a combination of the
products `Ψ i (y) Ψ i' (y')` that its derivatives of order below `j` in each variable vanish at the
points `(ξ, ξ)`, `ξ ∈ Ξ`; a pair of indices `(i, i')` is written as a function `Bool → ι`, and
`tensor` is the tensor product of subspaces. For `B = Unit` they are the conditions on a combination
of the `Ψ i`. -/
def jetConditions (B : Type) [Fintype B] {ι : Type} (Ψ : ι → D.holomorphic) (Ξ : Set (Fin n → ℝ))
    (j : ℕ) : Submodule ℂ ((B → ι) → ℂ) :=
  ⨆ (y : D.domain) (_ : y.1 ∈ Ξ), tensor fun _ ↦ (D.vanishingIdeal y j).jets ℂ Ψ

/-- The *diagonal condition count*, the number of independent conditions that the whole diagonal
imposes in order `j` on the products of two functions `Ψ`: the dimension of `jetConditions` at all
points. It imitates the Hilbert function of a thickened diagonal. For the monomials `1, t, …, t ^ k`
on a line it is `2 k + 1` in order `j = 1`, and `(k + 1) ^ 2` in order `j = k + 1`. -/
def diagonalConditionCount {ι : Type} (Ψ : ι → D.holomorphic) (j : ℕ) : ℕ :=
  finrank ℂ (D.jetConditions Bool Ψ .univ j)

variable {D} {Λ Γ Γ₀ : Subgroup D.aut} {B ι : Type} [Fintype B] {Ψ : ι → D.holomorphic}
  {Ξ Ξ' : Set (Fin n → ℝ)} {j j' k w : ℕ}

/-! ### Counting conditions -/

/-- The conditions on a union are the sums of conditions on its members. -/
theorem jetConditions_iUnion {A : Type} (Z : A → Set (Fin n → ℝ)) :
    D.jetConditions B Ψ (⋃ a, Z a) j = ⨆ a, D.jetConditions B Ψ (Z a) j := by
  simp only [jetConditions, Set.mem_iUnion, iSup_exists]
  exact iSup_comm

variable [Fintype ι]

/-- The conditions at one point `g y` are the products of jets at `y` of the translates `Ψ i ∣ g`,
in any weight. -/
theorem IsRealAut.jetConditions_singleton {g} (hg : D.IsRealAut g) (y : D.domain) :
    D.jetConditions B Ψ {g *ᵥ y} j =
      tensor fun _ ↦ (D.vanishingIdeal y j).jets ℂ (hg.slashHom w ∘ Ψ) := by
  have jets : (D.vanishingIdeal y j).jets ℂ (hg.slashHom w ∘ Ψ) =
      (D.vanishingIdeal (hg.onDomain y) j).jets ℂ Ψ :=
    (Ideal.jets_comp_le fun _ ↦ hg.slashHom_mem_vanishingIdeal.2).antisymm
      (Ideal.jets_le_jets_comp fun _ ↦ hg.slashHom_mem_vanishingIdeal.1)
  simp [jets, jetConditions, Subtype.val_inj (b := hg.onDomain y)]

/-- Let the linear maps `P l` take the functions with a zero of order `j` at a point of `Ξ` into an
ideal `I`. Then the jets along `I` of the products of their values on `Ψ` are jet conditions. -/
theorem jets_prod_le_jetConditions {I : Ideal D.holomorphic} {y : D.domain} (hy : y.1 ∈ Ξ)
    {P : B → End ℂ D.holomorphic} (hP : ∀ l, ∀ f ∈ D.vanishingIdeal y j, P l f ∈ I) :
    I.jets ℂ (fun p ↦ ∏ l, P l (Ψ (p l))) ≤ D.jetConditions B Ψ Ξ j :=
  calc _ ≤ tensor fun l ↦ I.jets ℂ (P l ∘ Ψ) := Ideal.jets_prod_le_tensor
    _ ≤ tensor fun _ ↦ (D.vanishingIdeal y j).jets ℂ Ψ :=
      tensor_mono fun l ↦ Ideal.jets_comp_le (hP l)
    _ ≤ _ := le_iSup₂_of_le y hy le_rfl

/-- **Conditions spread as zeros do.** Let the values at `y` of operators `δ a`, such as
derivatives, detect the order `j` there, and let the operators lower the order `j'` at any point to
at least `i`. Let the products of their values on `Ψ` lie in a space `W` of functions in which zeros
of order `i` on `Ξ'` force a zero at `y`. Then the products of jets of order below `j` at `y` are
jet conditions of order `j'` on `Ξ'`. -/
theorem tensor_jets_le_jetConditions {α : Type} {δ : α → End ℂ D.holomorphic} {y : D.domain}
    (detects : ∀ f, (∀ a, evalAtPoint y (δ a f) = 0) → f ∈ D.vanishingIdeal y j) {i : ℕ}
    (lowers : ∀ x a, ∀ f ∈ D.vanishingIdeal x j', δ a f ∈ D.vanishingIdeal x i)
    {W : Submodule ℂ D.holomorphic} (mem : ∀ (u : B → α) (p : B → ι), ∏ l, δ (u l) (Ψ (p l)) ∈ W)
    (spreads : ∀ G ∈ W, (∀ x : D.domain, x.1 ∈ Ξ' → G ∈ D.vanishingIdeal x i) → G.1 y = 0) :
    (tensor fun _ ↦ (D.vanishingIdeal y j).jets ℂ Ψ) ≤ D.jetConditions B Ψ Ξ' j' := by
  -- The values of the operators span the jets at `y`. So it suffices to treat the values at `y` of
  -- their products `P`.
  classical
  let φ (a) := (evalAtPoint y).toLinearMap ∘ₗ δ a
  refine tensor_le (fun _ ↦ Ideal.jets_le_span (φ := φ) detects) fun c hc ↦ ?_
  choose u (eq : ∀ l, (φ (u l) <| Ψ ·) = c l) using hc
  let P (p : B → ι) := ∏ l, δ (u l) (Ψ (p l))
  have values : (fun p ↦ ∏ l, c l (p l)) = (evalAtPoint y <| P ·) := by simp [← eq, P, φ]
  rw [values]
  -- The vector of values is a jet along the ideal of the functions that vanish at `y`.
  suffices jets_le : (RingHom.ker (evalAtPoint y)).jets ℂ P ≤ D.jetConditions B Ψ Ξ' j' from
    Ideal.jets_le_iff.1 jets_le (evalAtPoint y).toLinearMap fun _ ↦ RingHom.mem_ker.1
  -- An equation `a` of the conditions on `Ξ'` is a relation of `P` to order `i` there, so at `y`.
  refine Ideal.jets_le_iff_forall_sum_smul_mem.2 fun a zero ↦ ?_
  have order (x : D.domain) (hx : x.1 ∈ Ξ') : ∑ p, a p • P p ∈ D.vanishingIdeal x i :=
    Ideal.jets_le_iff_forall_sum_smul_mem.1
      (jets_prod_le_jetConditions hx fun l ↦ lowers x (u l)) a zero
  exact spreads _ (sum_smul_mem _ _ fun p _ ↦ mem u p) order

/-- If there are fewer jet conditions than tuples of indices `e q`, a nontrivial combination of the
products `∏ l, Ψ (e q l)` satisfies them. So it vanishes to order `j` at each `y ∈ Ξ`, also
when maps `P l` that keep the order `j` at `y` are applied to the factors. -/
theorem exists_sum_smul_prod_mem_vanishingIdeal {β : Type} [Fintype β] (e : β → B → ι)
    (lt : finrank ℂ (D.jetConditions B Ψ Ξ j) < Fintype.card β) :
    ∃ c : β → ℂ, c ≠ 0 ∧ ∀ y : D.domain, y.1 ∈ Ξ → ∀ P : B → End ℂ D.holomorphic,
      (∀ l, ∀ f ∈ D.vanishingIdeal y j, P l f ∈ D.vanishingIdeal y j) →
        ∑ q, c q • ∏ l, P l (Ψ (e q l)) ∈ D.vanishingIdeal y j := by
  -- The restrictions `V` of the conditions to the tuples satisfy a nontrivial equation `c`.
  classical
  let V := (D.jetConditions B Ψ Ξ j).map (.funLeft ℂ ℂ e)
  have proper : V < ⊤ := lt_top_of_finrank_lt_finrank <| by
    simpa using (finrank_map_le ..).trans_lt lt
  obtain ⟨b, ne, zero⟩ := V.exists_le_ker_of_lt_top proper
  obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ β).surjective b
  refine ⟨c, by simpa using ne, fun y hy P keeps ↦ ?_⟩
  -- The jets at `y` of the products lie in `V`, so `c` is a relation of them to order `j`.
  have jets_le : (D.vanishingIdeal y j).jets ℂ (fun q ↦ ∏ l, P l (Ψ (e q l))) ≤ V :=
    Ideal.jets_le_iff.2 fun φ hφ ↦
      mem_map_of_mem (Ideal.jets_le_iff.1 (jets_prod_le_jetConditions hy keeps) φ hφ)
  exact Ideal.jets_le_iff_forall_sum_smul_mem.1 jets_le c zero

/-- There are at most `j ^ D.dim` independent jets of order below `j` at a point. -/
theorem finrank_jets_le (y : D.domain) :
    finrank ℂ ((D.vanishingIdeal y j).jets ℂ Ψ) ≤ j ^ D.dim := by
  -- The partial derivatives whose exponents are all below `j` detect the order.
  let φ (a : Fin D.dim → Fin j) := (evalAtPoint y).toLinearMap ∘ₗ
    multiIterate D.fixedChart.derivation (Finsupp.equivFunOnFinite.symm (a ·))
  have detects (f) (zero : ∀ a, φ a f = 0) : f ∈ D.vanishingIdeal y j :=
    D.fixedChart.mem_vanishingIdeal_iff.2 fun α lt ↦ by
      simpa [φ] using zero fun i ↦ ⟨α i, (α.le_degree i).trans_lt lt⟩
  simpa using (finrank_mono (Ideal.jets_le_span (f := Ψ) detects)).trans (finrank_range_le_card _)

/-- A finite set imposes at most `j ^ D.dim` conditions of order `j` per point and factor. -/
theorem finrank_jetConditions_le (𝒩 : Finset (Fin n → ℝ)) :
    finrank ℂ (D.jetConditions B Ψ 𝒩 j) ≤ 𝒩.card * (j ^ D.dim) ^ Fintype.card B := by
  classical
  have eq : D.jetConditions B Ψ 𝒩 j =
      ⨆ y ∈ 𝒩.subtype (· ∈ D.domain), tensor fun _ ↦ (D.vanishingIdeal y j).jets ℂ Ψ := by
    simp [jetConditions]
  grw [eq, finrank_biSup_tensor_le, finrank_jets_le, Finset.sum_const, 𝒩.card_subtype,
    𝒩.card_filter_le]
  simp

/-! ### A common factor -/

/-- Let `h ≠ 0` be a holomorphic function. The jet conditions of order `j` at all points of the
domain are combinations of those at the points where `h` is not zero. This is the identity
theorem. -/
theorem jetConditions_univ_le {h : D.holomorphic} (ne : h ≠ 0) :
    D.jetConditions B Ψ .univ j ≤ D.jetConditions B Ψ ((↑) '' h.1.support) j := by
  -- The partial derivatives `δ α` of order below `j` detect the order `j` at each point.
  let δ (α : {α : Fin D.dim →₀ ℕ // α.degree < j}) := multiIterate D.fixedChart.derivation α.1
  have order {x f} : f ∈ D.vanishingIdeal x j ↔ ∀ α, evalAtPoint x (δ α f) = 0 :=
    D.fixedChart.mem_vanishingIdeal_iff.trans Subtype.forall'
  have lowers (x α f) (hf : f ∈ D.vanishingIdeal x j) : δ α f ∈ D.vanishingIdeal x 1 := by
    simpa [vanishingIdeal] using order.1 hf α
  refine iSup₂_le fun y _ ↦ tensor_jets_le_jetConditions (fun _ ↦ order.2) lowers
    (fun _ _ ↦ mem_top) fun G _ zero ↦ ?_
  -- A function `G` that is zero where `h` is not has `h G = 0`.
  have product : h * G = 0 := Subtype.ext <| funext fun x ↦ by
    simpa [vanishingIdeal, or_iff_not_imp_left] using zero x
  simp [(mul_eq_zero_iff_left ne).1 product]

/-- **A common factor costs nothing.** Let `h ≠ 0`, and let the multiples `h F a` lie in the span of
the functions `Ψ`. Then the whole diagonal imposes at least as many conditions of order `j` on the
`Ψ` as on the `F a`. -/
theorem diagonalConditionCount_le_of_mul_mem_span {α : Type} [Fintype α] {F : α → D.holomorphic} {h}
    (ne : h ≠ 0) (mem : ∀ a, h * F a ∈ span ℂ (.range Ψ)) :
    D.diagonalConditionCount F j ≤ D.diagonalConditionCount Ψ j := by
  -- Write `h F = A Ψ`. The conditions on `F` lie in the image of those on `Ψ` under the tensor
  -- square `T` of `A`.
  choose A hA using fun a ↦ (mem_span_range_iff_exists_fun ℂ).1 (mem a)
  let T := (Matrix.of fun (p : Bool → α) (r : Bool → ι) ↦ ∏ l, A (p l) (r l)).mulVecLin
  suffices image : D.jetConditions Bool F .univ j ≤ (D.jetConditions Bool Ψ .univ j).map T from
    (finrank_mono image).trans (finrank_map_le T _)
  -- It suffices to look at the points `y` with `h y ≠ 0`. There `f` and `h f` have the same order,
  -- so the jets of `F` are jets of `h F`.
  refine (jetConditions_univ_le ne).trans <| iSup₂_le fun y hy ↦ ?_
  have cancel (f) (product : h * f ∈ D.vanishingIdeal y j) : f ∈ D.vanishingIdeal y j :=
    (Ideal.IsMaximal.mul_mem_pow _ product).resolve_left (by simpa using hy)
  refine (tensor_mono fun _ ↦ Ideal.jets_le_jets_comp (P := .mulLeft ℂ h) cancel).trans
    (span_le.2 ?_)
  -- Take the product of the values on `h F` of two jets `φ l` at `y`.
  rintro _ ⟨v, hv, rfl⟩
  choose φ hφ (eq : ∀ l, (φ l <| h * F ·) = v l) using hv
  have jet (l) : (φ l <| Ψ ·) ∈ (D.vanishingIdeal y j).jets ℂ Ψ := mem_map_of_mem (hφ l)
  refine ⟨_, mem_iSup_of_mem y (mem_iSup_of_mem trivial (prod_mem_tensor jet)), funext fun p ↦ ?_⟩
  calc ∑ r : Bool → ι, (∏ l, A (p l) (r l)) * ∏ l, φ l (Ψ (r l))
      = ∏ l, ∑ i, A (p l) i * φ l (Ψ i) := by
        simp only [Fintype.prod_sum, Finset.prod_mul_distrib]
    _ = ∏ l, v l (p l) := by simp [← eq, ← hA]

/-! ### Test sets -/

variable {κ : Type} [Fintype κ] {z : (Fin n → ℝ) → κ → ℂ} {c : ℕ}

variable (D) in
/-- The set `Ξ'` forces vanishing on `Ξ` with the slope `c`: each form of weight `l`, for any
arithmetic group, that vanishes to order `c (l + 1)` at the points of `Ξ'` vanishes on `Ξ`. The
model is a polynomial of degree `l` in one variable with a zero of order `l + 1`, which is zero. It
is the hypothesis under which counts of conditions pass from `Ξ'` to `Ξ`. -/
def ForcesVanishing (c : ℕ) (Ξ' Ξ : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃Λ : Subgroup D.aut⦄, Λ.FiniteIndex → ∀ l, ∀ F ∈ D.formSpace Λ l,
    (∀ x : D.domain, x.1 ∈ Ξ' → F ∈ D.vanishingIdeal x (c * (l + 1))) →
      ∀ y : D.domain, y.1 ∈ Ξ → F.1 y = 0

/-- A larger set forces vanishing on a smaller set. -/
theorem ForcesVanishing.mono (spread : D.ForcesVanishing c Ξ' Ξ) {Z' Z} (larger : Ξ' ⊆ Z')
    (smaller : Z ⊆ Ξ) : D.ForcesVanishing c Z' Z := fun _ hΛ l F hF order y hy =>
  spread hΛ l F hF (fun x hx => order x (larger hx)) y (smaller hy)

/-! ### A test set for the points that commute with given matrices

A rational matrix `M` is a *Hodge class* at a point `x` (`IsHodgeMatrix`) if it commutes with `ad x`
and its Hodge norm is at most that of the identity. For example, an automorphism is one at its fixed
points, and the projection onto a subalgebra is one at the points that normalise it. Bounds are
terms `τ s` of a fast-growing sequence (`GrowthScale`), and one may think of `τ (s + c)` as a fixed
power of `τ s`. They bound the Killing discriminant (`DiscrLE`) and the denominators of the
matrices. Away from the cusps and up to a group of index `i` in the integral automorphisms,
reduction theory leaves `i` times polynomially many pairs of a matrix and a nearby point. Schwarz's
lemma and the maximum principle turn their points into a test set. -/

section Hodge

open Set GeneralLinearGroup Pointwise

variable {τ : GrowthScale} {s : ℕ}

variable {𝒟 : Set (Matrix (Fin n) (Fin n) ℚ)} {H : Set D.aut} (disc : D.DiscrLE τ s)
  (Γ₀ : Subgroup D.aut) [Γ₀.FiniteIndex] (small : ∀ M ∈ 𝒟, M.den ≤ τ s)
  (conj_mem : ∀ γ ∈ Γ₀, ∀ M ∈ 𝒟, ∀ M' ∈ 𝒟, SemiconjBy (toRat γ.1).1 M M' → γ ∈ H)
include disc small conj_mem

/-- **Finitely many points, up to the maps that conjugate the matrices.** Let the term `τ s` of a
growth scale bound the Killing discriminant (`DiscrLE`) and the denominators of the rational
matrices in `𝒟`. Let `Γ₀` have finite index `i`, and let `H` hold each member of `Γ₀` that
conjugates one matrix in `𝒟` to another. There is a set `𝒩` of at most `τ (s + 160) i` points as
follows. Let `M ∈ 𝒟` be a Hodge class at `x` (`IsHodgeMatrix`), and let all nonzero integral vectors
have squared Hodge norm at least `1 / τ (s + 140)` at `x` (`IsThick`). Then `M` is a Hodge class at
some point of `H 𝒩` whose Hodge norm is that of `x` up to the factor `τ (s + 150)`
(`HodgeNormsComparable`). The level `s + 140` is what the zero estimate below needs, and
`exists_net_of_mark` adds `10` and `20` to it. -/
theorem exists_net_isHodgeMatrix :
    ∃ 𝒩 : Finset (Fin n → ℝ), 𝒩.card ≤ τ (s + 160) * Γ₀.index ∧ ∀ M ∈ 𝒟, ∀ x,
      D.IsHodgeMatrix M x → D.IsThick (τ (s + 140)) x → ∃ p ∈ H • (𝒩 : Set _),
        D.IsHodgeMatrix M p ∧ D.HodgeNormsComparable (τ (s + 150)) x p := by
  -- The matrices have small denominators and operator norms, so by Mahler compactness each member
  -- of `A` is near one of a small subset `S`, modulo `Γ₀`.
  let A := {a : _ × _ | a.1 ∈ 𝒟 ∧ D.IsHodgeMatrix a.1 a.2 ∧ D.IsThick (τ (s + 140)) a.2}
  have norm_le (a) (ha : a ∈ A) (v) :
      D.hodgeNormSq a.2 (a.1.map (↑) *ᵥ v) ≤ τ (s + 140) * D.hodgeNormSq a.2 v :=
    (ha.2.1.hodgeNormSq_mulVec_le v).trans <|
      mul_le_mul_of_nonneg_right (by small [disc.dim_le]) (hodgeNormSq_nonneg ha.2.1.mem v)
  obtain ⟨S, subset, card_S, net⟩ := exists_net_of_mark (A := A) (disc.mono le_self_add)
    Γ₀ Prod.snd (fun a _ ↦ a.1) (fun a ha ↦ ha.2.2) (fun a ha _ ↦ by small [small _ ha.1])
    fun a ha _ ↦ norm_le a ha
  classical
  refine ⟨S.image Prod.snd, Finset.card_image_le.trans card_S, fun M hM x hx thick ↦ ?_⟩
  -- Let `γ` take `(M, x)` towards `a`. Its inverse takes `a` back.
  obtain ⟨a, mem_S, γ, hγ, near, forth⟩ := net (M, x) ⟨hM, hx, thick⟩
  have conj : SemiconjBy (toRat γ.1⁻¹).1 a.1 M := by
    simpa only [map_inv] using (forth none).units_inv_symm_left
  have back : D.HodgeNormsComparable (τ (s + 150)) (γ⁻¹ • γ • x) (γ⁻¹ • a.2) :=
    near.mulVec (isRealAut_coe γ⁻¹)
  obtain ⟨mem, hodge, -⟩ := subset mem_S
  have locus : D.IsHodgeMatrix M (γ⁻¹ • a.2) :=
    by simpa only [toRat_smul] using!
      hodge.of_semiconjBy (toRat_mem_rationalGroup_iff.2 γ⁻¹.2) conj
  exact ⟨_, ⟨γ⁻¹, conj_mem _ (inv_mem hγ) _ mem M hM conj, _, Finset.mem_image_of_mem _ mem_S, rfl⟩,
    locus, by simpa using back⟩

/-- **Zero estimate on the points at which given matrices are Hodge classes.** Let the term `τ s` of
a fast growing sequence bound the Killing discriminant (`DiscrLE`) and the denominators of the
rational matrices in `𝒟`, let `Γ₀` be a group of finite index `i`, and let `H` hold each member of
`Γ₀` that conjugates one matrix in `𝒟` to another. There is a set `𝒩` of at most `τ (s + 160) i`
points such that a form of weight `l` with zeros of order `τ (s + 175) (l + 1)` on `H 𝒩` vanishes at
all points at which some `M ∈ 𝒟` is a Hodge class (`IsHodgeMatrix`). -/
theorem exists_forcesVanishing_isHodgeMatrix :
    ∃ 𝒩 : Finset (Fin n → ℝ), 𝒩.card ≤ τ (s + 160) * Γ₀.index ∧ D.ForcesVanishing (τ (s + 175))
      (H • (𝒩 : Set _)) {x | ∃ M ∈ 𝒟, D.IsHodgeMatrix M x} := by
  obtain ⟨𝒩, card_le, dense⟩ := exists_net_isHodgeMatrix disc Γ₀ small conj_mem
  refine ⟨𝒩, card_le, fun Λ hΛ k F ⟨f, form, (values : D.restrict f = F)⟩ vanishes x
    ⟨M, hM, hodge⟩ ↦ ?_⟩
  -- The points that commute with `M` form a weakly special subdomain with small data
  -- (`IsSmallSlice`), so the maximum principle applies to the form `f` that `F` restricts.
  let V := D.commutant M
  have slice : D.IsSmallSlice V x τ (s + 100) := hodge.isSmallSlice disc (small M hM)
  have zero : EqOn f 0 (D.slice V x) := by
    have slope : τ (s + 170) * (3 * n * k + 1) ≤ τ (s + 175) * (k + 1) := by
      grw [← show τ (s + 170) * (3 * n + 1) ≤ τ (s + 175) by small [disc.dim_le]]
      lia
    have growth : f ∈ D.growthLE (3 * n * k) := automorphicForms_le_growthLE k form
    -- Each point `z` of it without short integral vectors is near a point `p` of `H 𝒩`.
    refine slice.eqOn_zero_of_high_order_zeros
      (growthLE_le_bounded (sep_subset ..) growth) slope fun z ⟨hz, thick⟩ ↦ ?_
    obtain ⟨p, hp, fixed, near⟩ := dense M hM z (hodge.mem_slice_iff.1 hz) thick
    lift p to D.domain using fixed.mem
    have order : VanishesToOrder f p (τ (s + 175) * (k + 1)) (nhdsWithin p (D.slice V x)) :=
      (vanishesToOrder_of_mem_vanishingIdeal (vanishes p hp) values).mono
        (nhdsWithin_mono _ (sep_subset ..))
    exact ⟨p, hodge.mem_slice_iff.2 fixed, near, order⟩
  exact (congrFun values x).symm.trans (zero (self_mem_slice x.2))

end Hodge

/-! ### The upper bound

The forms `z` of weight `w` embed `Γ₀ \ X` in projective space (`GeneratesForms`). The number `Q`
bounds the slope `c` and the weight that a derivative adds, which is about `w ^ 2 dim X`. -/

/-- A form for `Γ` with zeros of order `j` on `Ξ'` has them on the orbit `Γ Ξ'`, as `Γ` fixes it. -/
theorem mem_vanishingIdeal_of_mem_orbit {G} (form : G ∈ D.formSpace Γ k)
    (order : ∀ x : D.domain, x.1 ∈ Ξ' → G ∈ D.vanishingIdeal x j) (x : D.domain)
    (hx : x.1 ∈ Zariski.orbit Γ Ξ') : G ∈ D.vanishingIdeal x j := by
  obtain ⟨γ, hγ, x', hx', eq⟩ := hx
  rw [← (mem_formSpace_iff.1 form).2 γ⁻¹ (inv_mem hγ), IsRealAut.slashHom_mem_vanishingIdeal]
  exact order _ (show γ⁻¹ • x.1 ∈ Ξ' by simpa [← eq])

variable [Γ.FiniteIndex] {Q : ℕ} (generates : D.GeneratesForms Γ₀ w z) (le : Γ ≤ Γ₀)
  (degree : k ∈ Set.Ioc 0 j) (c_lt : c < Q)
include generates le degree c_lt

/-- **Upper bound for the number of conditions.** Let forms `z` of weight `w` embed `Γ₀ \ X` in
projective space (`GeneratesForms`), let `Γ ≤ Γ₀` be arithmetic (of finite index), and let the `Ψ i`
be forms for `Γ` of weight `w k`, `0 < k ≤ j`. Suppose that forms of weight `l` with zeros of order
`c (l + 1)` on the orbit `Γ Ξ'` vanish on `Ξ` (`ForcesVanishing`). Then the conditions of order
`j` on `Ξ` for products of `#B` of the `Ψ i` (`jetConditions`) are combinations of those of order
`j Q ^ 2` on `Ξ'`. Here `Q > c` and `Q ≥ (#B + 1) (dim X + 2) w ^ 2`, so that `j Q` exceeds the
weight of a product of `#B` covariant derivatives of order `j` of the `Ψ i`. -/
theorem GeneratesForms.jetConditions_le_of_forcesVanishing
    (large : (Fintype.card B + 1) * (D.dim + 2) * w ^ 2 ≤ Q)
    (forms : ∀ i, Ψ i ∈ D.formSpace Γ (w * k))
    (spread : D.ForcesVanishing c (Zariski.orbit Γ Ξ') Ξ) :
    D.jetConditions B Ψ Ξ j ≤ D.jetConditions B Ψ Ξ' (j * Q ^ 2) := by
  -- Covariant derivatives detect the order at `y ∈ Ξ`. They are forms, so their zeros spread
  -- from `Ξ'` to `y`. To define them, choose `D.dim + 1` of the `z_i`, called
  -- `a`, whose Wronskian is nonzero at `y`.
  classical
  refine iSup₂_le fun y hy => ?_
  obtain ⟨J, etale⟩ := generates.exists_wronskian_component_ne_zero y
  set a := D.holomorphicComponent z ∘ J
  have ha (i) : a i ∈ D.formSpace Γ w := formSpace_anti le (generates.mem_formSpace (J i))
  -- The iterated covariant derivatives `word l` of length `j` detect the order at `y`.
  let word (l : List.Vector _ j) := covariantDerivWord w D.fixedChart.derivation a k l.1
  have detects (f) (zero : ∀ l, evalAtPoint y (word l f) = 0) : f ∈ D.vanishingIdeal y j := by
    apply Ideal.pow_le_pow_right j.le_succ
    apply D.fixedChart.iterate_differentialSquare_le_vanishingIdeal
    exact mem_iterate_differentialSquare_of_covariantDerivWord generates.pos degree.1.ne'
      (by simp [etale]) fun l hl => zero ⟨l, hl⟩
  -- They and their products are forms.
  set weight := w * (k + j * ((D.dim + 1) * w))
  have derivative (l i) : word l (Ψ i) ∈ D.formSpace Γ weight := by
    simpa only [l.2] using
      covariantDerivWord_mem_formSpace (l := l.1) generates.pos ha (forms i)
  have product (u : B → _) (p : B → ι) :
      ∏ l, word (u l) (Ψ (p l)) ∈ D.formSpace Γ (∑ _ : B, weight) :=
    SetLike.prod_mem_graded _ _ _ fun _ _ ↦ derivative ..
  -- The weight of a product is below `j Q`. Each derivative costs one order, so the order that
  -- forces vanishing remains.
  have pos : 0 < weight := by positivity [generates.pos, degree.1]
  have weight_le : weight ≤ j * (D.dim + 2) * w ^ 2 := by
    unfold weight
    grw [degree.2.trans (Nat.le_mul_of_pos_right j generates.pos)]
    linarith
  have lt := calc ∑ _ : B, weight + 1
    _ ≤ (Fintype.card B + 1) * weight := by simpa [add_one_mul]
    _ ≤ (Fintype.card B + 1) * (j * (D.dim + 2) * w ^ 2) := by grw [weight_le]
    _ = j * ((Fintype.card B + 1) * (D.dim + 2) * w ^ 2) := by ring
    _ ≤ j * Q := by grw [large]
  have room := calc c * (∑ _ : B, weight + 1) + j
    _ ≤ c * (j * Q) + j * Q := add_le_add (by grw [lt]) (Nat.le_mul_of_pos_right j c_lt.pos)
    _ ≤ j * Q ^ 2 := by grw [← add_one_mul, Nat.add_one_le_of_lt c_lt, mul_left_comm, sq]
  have loses (x l f) (hf : f ∈ D.vanishingIdeal x (j * Q ^ 2)) :
      word l f ∈ D.vanishingIdeal x (c * (∑ _ : B, weight + 1)) :=
    covariantDerivWord_mem_pow (Ideal.pow_le_pow_right (by rwa [l.2]) hf)
  -- A form `G` for `Γ` with this order on `Ξ'` has it on the orbit, so it vanishes at `y`.
  exact tensor_jets_le_jetConditions detects loses product fun G form zero ↦
    spread ‹_› _ G form (mem_vanishingIdeal_of_mem_orbit form zero) y hy

/-- **A combination with zeros of high order.** Let forms of weight `w` embed `Γ₀ \ X`, let the
`Ψ i` be forms of weight `w k`, `0 < k ≤ j`, for an arithmetic group `Γ ≤ Γ₀`. Let the orbit of a
finite set `𝒩` force vanishing on `Ξ` with a slope `c < Q`, where `Q ≥ 2 (dim X + 2) w ^ 2`. If
there are more than `|𝒩| (j Q ^ 2) ^ dim X` forms, a nontrivial combination of them vanishes to
order `j` on `Ξ`. -/
theorem GeneratesForms.exists_sum_smul_mem_vanishingIdeal (large : 2 * (D.dim + 2) * w ^ 2 ≤ Q)
    (forms : ∀ i, Ψ i ∈ D.formSpace Γ (w * k)) {𝒩 : Finset (Fin n → ℝ)}
    (spread : D.ForcesVanishing c (Zariski.orbit Γ 𝒩) Ξ)
    (many : 𝒩.card * (j * Q ^ 2) ^ D.dim < Fintype.card ι) :
    ∃ a : ι → ℂ, a ≠ 0 ∧ ∀ y : D.domain, y.1 ∈ Ξ → ∑ i, a i • Ψ i ∈ D.vanishingIdeal y j := by
  -- The conditions on `Ξ` are among those of order `j Q ^ 2` on `𝒩`, which are few.
  have few := calc finrank ℂ (D.jetConditions Unit Ψ Ξ j)
    _ ≤ finrank ℂ (D.jetConditions Unit Ψ 𝒩 (j * Q ^ 2)) := finrank_mono <|
      generates.jetConditions_le_of_forcesVanishing le degree c_lt large forms spread
    _ ≤ 𝒩.card * (j * Q ^ 2) ^ D.dim := by simpa using finrank_jetConditions_le (B := Unit) 𝒩
  obtain ⟨a, ne, vanishes⟩ :=
    exists_sum_smul_prod_mem_vanishingIdeal (fun i _ ↦ i) (few.trans_lt many)
  exact ⟨a, ne, fun y hy ↦ by simpa using vanishes y hy 1 fun _ _ ↦ id⟩

end HermitianDatum
