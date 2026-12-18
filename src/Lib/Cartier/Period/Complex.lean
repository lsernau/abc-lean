import Lib.Cartier.Period.Cech
import Lib.Derivation.Taylor
import Lib.LinearAlgebra.Determinant.AlternatingMap

/-!
# The Čech–de Rham complex

This file provides the cup products from which `Lib.Cartier.Period.Cocycle` builds the Frobenius
pullback of a top form as a cocycle. The Čech–de Rham complex of an open cover consists of the
differential forms on the intersections of its members; its total differential `D` is the Čech
differential plus the exterior derivative. Here all functions lie in one field `Λ` over `k` with `n`
commuting derivations `∂ᵢ = δ i`, thought of as `∂/∂zᵢ`, and `ι` indexes the cover. A cochain has a
form for each word (list) in the members; the one for the empty word is its *global part*.

Local functions `mᵢ` and a closed global `1`-form `α` give a cocycle of total degree one, with the
forms `dmᵢ + α` and the functions `mᵢ - mⱼ`. For an `n × n` matrix of such cocycles,
`alternatingProduct` is the determinant formed with the cup product (`cupProduct`). Its coefficients
are polynomials in those of the entries. It is closed. On a member
of the cover where each column has a single form, it is `n!` times the wedge product of these.

Reference: Bott, Tu, Differential Forms in Algebraic Topology, 1982, §8 and §14.
-/

open Module Set

namespace Cech

variable {k Λ ι : Type} [CommRing k] [Field Λ] [Algebra k Λ] {n : ℕ}

variable (Λ ι n) in
/-- A Čech–de Rham cochain: a differential form for each word in the members of a cover, which lives
on their intersection. A form is a function on words in the indices of the coordinates; its value
on `[1, 3]` is the coefficient of `dz₁ ∧ dz₃`. Neither function is required to be alternating. -/
abbrev Cochain : Type := List ι → List (Fin n) → Λ

/-- The wedge product of forms with a `1`-form, which is given by its `n` coefficients. -/
def formWedge : (Fin n → Λ) →ₗ[Λ] End Λ (List (Fin n) → Λ) :=
  coboundary ∘ₗ .inr .. ∘ₗ (LinearMap.mul Λ Λ).compLeft _

/-- The wedge product of cochains with a global `1`-form. It has the sign `(-1)^q` on words of
length `q`. -/
def wedge : (Fin n → Λ) →ₗ[Λ] End Λ (Cochain Λ ι n) := coboundary ∘ₗ .inl .. ∘ₗ formWedge

/-! ### The total differential -/

variable (δ : Fin n → Derivation k Λ Λ)

/-- The exterior derivative of forms, for the partial derivatives `δ`. -/
def extDeriv : End k (List (Fin n) → Λ) := coboundary (0, (δ ·))

/-- The total differential of the Čech–de Rham complex: the sum of the Čech differential and the
exterior derivative, the latter with the sign `(-1)^q` on words of length `q`. -/
abbrev totalDifferential : End k (Cochain Λ ι n) := coboundary (extDeriv δ, 1)

/-- The sums `∑ᵢ ∂ᵢ yᵢ` of partial derivatives, that is, the coefficients of the exact forms of top
degree. -/
def exactTopForms : Submodule k Λ := ⨆ i, (δ i).range

/-- A partial derivative is the coefficient of an exact top form. -/
theorem apply_mem_exactTopForms (i : Fin n) (y : Λ) :
    δ i y ∈ exactTopForms δ := Submodule.mem_iSup_of_mem i ⟨y, rfl⟩

/-- A subgroup that contains the partial derivatives of the coefficients of a form contains the
coefficients of its exterior derivative. -/
theorem extDeriv_mem {x} {N : AddSubgroup Λ} (mem : ∀ i w, δ i (x w) ∈ N) (w) :
    extDeriv δ x w ∈ N :=
  coboundary_mem fun w _ ↦ ⟨zero_mem N, (mem · w)⟩

/-- **Leibniz rule** for a global function: `D (a γ) = a Dγ + da ∧ γ`. -/
theorem totalDifferential_smul (a : Λ) (γ : Cochain Λ ι n) :
    totalDifferential δ (a • γ) = a • totalDifferential δ γ + wedge (δ · a) γ :=
  -- The Leibniz rule passes from functions to forms, then to cochains (`coboundary_comp`).
  have functions (i x) : δ i (a * x) = a * δ i x + δ i a * x := by simp [mul_comm]
  have forms (x) : extDeriv δ (a • x) = a • extDeriv δ x + formWedge (δ · a) x :=
    coboundary_comp (.mul k Λ a) (by simp) functions
  -- The Čech part commutes with multiplication by `a`.
  coboundary_comp (Algebra.lsmul k k _ a) forms fun _ _ ↦ (add_zero _).symm

variable {δ} (comm : Derivation.IsCommuting δ)

section Commuting

include comm

/-- The total differential has square zero if the partial derivatives commute. -/
theorem totalDifferential_totalDifferential (γ : Cochain Λ ι n) :
    totalDifferential δ (totalDifferential δ γ) = 0 :=
  have forms (x) : extDeriv δ (extDeriv δ x) = 0 :=
    coboundary_coboundary (by simp) (by simp) comm
  coboundary_coboundary forms (by simp) (by simp)

/-- **Leibniz rule** for a closed global `1`-form: `D (α ∧ γ) = -α ∧ Dγ`. -/
theorem totalDifferential_wedge {α : Fin n → Λ} (hα : ∀ s t, δ s (α t) = δ t (α s))
    (γ : Cochain Λ ι n) : totalDifferential δ (wedge α γ) = -wedge α (totalDifferential δ γ) := by
  -- The operators `∂ₛ + αₛ` commute, so `D + α ∧` has square zero, like `D` and `α ∧`.
  let d : End k (List (Fin n) → Λ) := coboundary (0, fun s ↦ δ s + .mul k Λ (α s))
  have forms (x) : d x = extDeriv δ x + formWedge α x := coboundary_comp 1 (by simp) (by simp)
  have cochains (γ) : coboundary (d, 1) γ = totalDifferential δ γ + wedge (ι := ι) α γ :=
    coboundary_comp 1 forms (by simp)
  have sum_forms (x) : d (d x) = 0 := coboundary_coboundary (by simp) (by simp) fun s t x ↦ by
    simp [comm s t, hα s t]
    ring
  have sum : coboundary (d, 1) (coboundary (d, 1) γ) = 0 :=
    coboundary_coboundary sum_forms (by simp) (by simp)
  have wedge_forms (x) : formWedge α (formWedge α x) = 0 :=
    coboundary_coboundary (by simp) (by simp) (by simp [mul_left_comm])
  have wedge_wedge : wedge α (wedge α γ) = 0 :=
    coboundary_coboundary wedge_forms (by simp) (by simp)
  -- Only the mixed terms remain in the square of the sum.
  simpa [cochains, totalDifferential_totalDifferential comm, wedge_wedge, eq_neg_iff_add_eq_zero]
    using sum

end Commuting

/-! ### Cup products -/

variable (Λ ι n) in
/-- The cochains `(ζ, h)` of total degree one: `1`-forms `ζᵢ` on the members of the cover, given by
their coefficients, and functions `hᵢⱼ` on the intersections of two members. -/
abbrev OneCochain : Type := (ι → Fin n → Λ) × (ι → ι → Λ)

/-- The cup product with a cochain `(ζ, h)` of degree one. It takes `γ` to the cochain with the
value `± ζᵢ ∧ γ [i, j, …] + hᵢⱼ γ [j, …]` on `[i, j, …]`, and without global part. -/
def cupProduct : OneCochain Λ ι n →ₗ[Λ] End Λ (Cochain Λ ι n) where
  toFun := fun (ζ, h) ↦ .pi fun
    | [] => 0
    | i :: l => h i (l.headD i) • .proj l - .proj (i :: l) ∘ₗ wedge (ζ i)
  map_add' _ _ := by ext γ (_ | _) : 2 <;> simp [add_smul, add_sub_add_comm]
  map_smul' _ _ := by ext γ (_ | _) : 2 <;> simp [smul_sub, mul_smul]

variable (δ) in
/-- The cochain `(dmᵢ + α, mᵢ - mⱼ)` of degree one for functions `mᵢ` on the members of the cover
and a global `1`-form `α`. It is linear over the constants, and a cocycle if `α` is closed. -/
def oneCochain : (ι → Λ) × (Fin n → Λ) →ₗ[k] OneCochain Λ ι n where
  toFun := fun (m, α) ↦ (fun i s ↦ δ s (m i) + α s, fun i j ↦ m i - m j)
  map_add' _ _ := by ext <;> simp [add_add_add_comm, add_sub_add_comm]
  map_smul' _ _ := by ext <;> simp [smul_sub]

include comm in
/-- The cup product with the cocycle `(dmᵢ + α, mᵢ - mⱼ)`, for a closed form `α`, takes a closed
cochain that vanishes on the empty word to a closed cochain. -/
theorem totalDifferential_cupProduct (m : ι → Λ) {α : Fin n → Λ}
    (hα : ∀ s t, δ s (α t) = δ t (α s))
    {γ : Cochain Λ ι n} (closed : totalDifferential δ γ = 0) (global : γ [] = 0) :
    totalDifferential δ (cupProduct (oneCochain δ (m, α)) γ) = 0 := by
  -- The product is `-D μ - α ∧ γ`, where `μ` is `mᵢ γ` on `[i, …]`.
  set D := totalDifferential (ι := ι) δ
  have leibniz (b : Λ) : D (b • γ) = wedge (δ · b) γ := by
    simp [D, totalDifferential_smul, closed]
  let μ : Cochain Λ ι n := fun l ↦ (l.map m).headD 0 • γ l
  have product : cupProduct (oneCochain δ (m, α)) γ = -D μ - wedge α γ := by
    ext1 (_ | ⟨i, l⟩)
    · simp [D, μ, cupProduct, wedge, global]
    -- On `[i, j, …]` the differentials of `μ` and `mᵢ γ` differ in the term that omits `i`.
    have next : μ l = m (l.headD i) • γ l := by cases l <;> simp [μ, global]
    have differ : D μ (i :: l) = D (m i • γ) (i :: l) + (μ l - m i • γ l) := by simp [D, μ]
    show (m i - m (l.headD i)) • γ l - wedge ((δ · (m i)) + α) γ (i :: l) = _
    simp [differ, leibniz, next, sub_smul]
    abel
  -- The first term is exact, and the differential of the second one is `α ∧ Dγ = 0`.
  simp [product, D, totalDifferential_totalDifferential comm, totalDifferential_wedge comm hα,
    closed]

/-- The function `1` on each member of the cover. -/
def unit : Cochain Λ ι n
  | [_] => Pi.single [] 1
  | _ => 0

/-- The determinant `∑ sign π · ω 0 (π 0) ∪ ⋯ ∪ ω (n - 1) (π (n - 1))` of a square matrix of
cochains of degree one, with the factors in the order of the rows. It is multilinear in the rows. -/
noncomputable def alternatingProduct :
    MultilinearMap (.id Λ) (fun _ : Fin n ↦ Fin n → OneCochain Λ ι n) (Cochain Λ ι n) :=
  ∑ π : Equiv.Perm (Fin n), π.sign • ((LinearMap.applyₗ unit).compMultilinearMap
    (.mkPiAlgebraFin Λ n _)).compLinearMap fun r ↦ cupProduct ∘ₗ .proj (π r)

variable {ω : Fin n → Fin n → OneCochain Λ ι n}

theorem alternatingProduct_apply : alternatingProduct ω = ∑ π : Equiv.Perm (Fin n),
    (π.sign : ℤ) • (List.ofFn fun r ↦ cupProduct (ω r (π r))).prod unit := by
  simp [alternatingProduct, Units.smul_def]

/-- Applying a scalar matrix `a` to every row of `ω` multiplies the alternating product by
`det a`. -/
theorem alternatingProduct_sum_smul (a : Matrix (Fin n) (Fin n) Λ) :
    alternatingProduct (fun r c ↦ ∑ i, a c i • ω r i) = a.det • alternatingProduct ω := by
  -- As a function of the columns of `ω`, the product is the alternatization of the diagonal
  -- product.
  let diagonal := (MultilinearMap.mkPiAlgebraFin Λ n (End Λ (Cochain Λ ι n))).compLinearMap
    fun r ↦ cupProduct ∘ₗ .proj (φ := fun _ ↦ _) r
  have columns (ω) : alternatingProduct ω = diagonal.alternatization (fun c r ↦ ω r c) unit := by
    simp [alternatingProduct_apply, MultilinearMap.alternatization_apply, diagonal, Units.smul_def]
  rw [columns, columns, ← LinearMap.smul_apply, ← AlternatingMap.map_sum_smul_eq_det_smul]
  simp only [Finset.sum_fn, Pi.smul_apply]

/-- A group of cochains that contains `unit` and is stable under the cup products with the entries
of a matrix contains their alternating product. -/
theorem alternatingProduct_mem {N : AddSubgroup (Cochain Λ ι n)} (unit_mem : unit ∈ N)
    (stable : ∀ r c, ∀ γ ∈ N, cupProduct (ω r c) γ ∈ N) : alternatingProduct ω ∈ N := by
  have product {m : ℕ} (r c : Fin m → Fin n) :
      (List.ofFn fun s ↦ cupProduct (ω (r s) (c s))).prod unit ∈ N := by
    induction m with
    | zero => exact unit_mem
    | succ m ih => simpa using stable _ _ _ (ih _ _)
  rw [alternatingProduct_apply]
  exact sum_mem fun π _ ↦ zsmul_mem (product id π) _

include comm in
/-- The alternating product of cocycles `(dmᵢ + α, mᵢ - mⱼ)` is closed if the forms `α` are
closed. -/
theorem totalDifferential_alternatingProduct (m : Fin n → Fin n → ι → Λ)
    {α : Fin n → Fin n → Fin n → Λ} (hα : ∀ r c s t, δ s (α r c t) = δ t (α r c s)) :
    totalDifferential δ (alternatingProduct fun r c ↦ oneCochain δ (m r c, α r c)) = 0 := by
  -- The unit is closed: its differential is `-d1` on `[i]` and `1 - 1` on `[i, j]`.
  have unit_closed : totalDifferential (ι := ι) δ unit = 0 := by
    -- The derivatives of the coefficients `0` and `1` lie in the zero subgroup.
    have constant : extDeriv δ (Pi.single [] 1) = 0 :=
      funext (extDeriv_mem δ (N := ⊥) (by rintro s (_ | _) <;> simp))
    ext1 (_ | ⟨i, _ | ⟨j, _ | _⟩⟩) <;> simp [unit, constant, ← Pi.zero_def]
  -- The factors preserve the closed cochains without global part.
  let N := (totalDifferential (ι := ι) δ).ker ⊓ (LinearMap.proj []).ker
  refine (alternatingProduct_mem (N := N.toAddSubgroup) ⟨unit_closed, rfl⟩ ?_).1
  exact fun r c γ ⟨closed, global⟩ ↦
    ⟨totalDifferential_cupProduct comm _ (hα r c) closed global, rfl⟩

/-- If the forms `ζᵢ` and the functions `hᵢⱼ` have coefficients in a subring `B` for all `i`, `j` in
the word `l`, then so has the value on `l` of the alternating product. -/
theorem alternatingProduct_apply_mem {B : Subring Λ} {l : List ι}
    (form_mem : ∀ r c, ∀ i ∈ l, ∀ s, (ω r c).1 i s ∈ B)
    (function_mem : ∀ r c, ∀ i ∈ l, ∀ j ∈ l, (ω r c).2 i j ∈ B) (w) :
    alternatingProduct ω l w ∈ B := by
  -- Take the cochains whose values on the words in the letters of `l` are forms `Ω` over `B`.
  let Ω := AddSubgroup.pi univ fun _ : List (Fin n) ↦ B.toAddSubgroup
  refine alternatingProduct_mem (N := .pi {l' | l' ⊆ l} fun _ ↦ Ω) ?_ ?_ l (.refl l) w trivial
  · -- The values of the unit are `0` and `1`.
    rintro (_ | ⟨i, _ | _⟩) - (_ | _) <;> simp [unit]
  -- A cup product has no global part, and both terms of its value on `i :: l'` lie in `Ω`.
  rintro r c γ mem (_ | ⟨i, l'⟩) subset
  · exact Ω.zero_mem
  obtain ⟨hi, tail⟩ := List.cons_subset.1 subset
  have next : l'.headD i ∈ l := by cases l' <;> simp_all
  have function : (ω r c).2 i (l'.headD i) • γ l' ∈ Ω :=
    fun w _ ↦ B.mul_mem (function_mem r c i hi _ next) (mem l' tail w trivial)
  have forms (x) (hx : x ∈ Ω) : formWedge ((ω r c).1 i) x ∈ Ω := fun _ _ ↦
    coboundary_mem fun w _ ↦ ⟨B.zero_mem, fun s ↦ B.mul_mem (form_mem r c i hi s) (hx w trivial)⟩
  have form : wedge ((ω r c).1 i) γ (i :: l') ∈ Ω :=
    coboundary_mem fun _ le ↦ ⟨forms _ (mem _ (List.Subset.trans le subset)), fun _ ↦ Ω.zero_mem⟩
  exact Ω.sub_mem function form

/-- If on the member `i` of the cover all entries of column `c` have `ζᵢ = α c` and `hᵢᵢ = 0`, then
the alternating product is `n! α₁ ∧ ⋯ ∧ αₙ` on that member. -/
theorem alternatingProduct_singleton {i : ι} {α : Fin n → Fin n → Λ}
    (form : ∀ r c, (ω r c).1 i = α c) (zero : ∀ r c, (ω r c).2 i i = 0) :
    alternatingProduct ω [i] (.finRange n) = n.factorial * (Matrix.of α).det := by
  -- The values of a product are minors: the first factor expands along the first row.
  have factor (r c γ) : cupProduct (ω r c) γ [i] = formWedge (α c) (γ [i]) := by
    simp [cupProduct, form, zero, wedge]
  have minor {m : ℕ} (r c w : Fin m → Fin n) :
      (List.ofFn fun s ↦ cupProduct (ω (r s) (c s))).prod unit [i] (.ofFn w) =
        ((Matrix.of α).submatrix c w).det := by
    induction m with
    | zero => simp [unit]
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, factor, Matrix.det_succ_row_zero]
      refine (coboundary_ofFn w).trans ?_
      simp [ih, Function.comp_def, mul_assoc]
  have term (π : Equiv.Perm (Fin n)) : (List.ofFn fun r ↦ cupProduct (ω r (π r))).prod unit [i]
      (.finRange n) = π.sign * (Matrix.of α).det := (minor id π id).trans (Matrix.det_permute ..)
  simp [alternatingProduct_apply, term, ← mul_assoc, ← Int.cast_mul, Fintype.card_perm]

end Cech
