import Lib.Valuation.Basic

/-!
# Čech cochains and Tate's acyclicity argument

This file gives the tools for Tate's proof that a Čech complex is exact. The points of the space are
the valuation rings of a field `L` over a ring `k`. A set `S ⊆ L` stands for the set of the points
that contain it, called an open set; so unions of sets give intersections of open sets. A function
`f ≠ 0` covers `S` by two parts, where `f` and where `f⁻¹` is regular (a Laurent cover).

As the space is compact, a property that holds near each point and passes from the parts of Laurent
covers to the whole holds everywhere (`Cech.IsCover.laurent_induction`). Exactness of a complex of
sections passes in this way if sections glue and split (`Cech.IsExactOn.inf`). The complexes
in question consist of functions on words (lists), with the differential `Cech.coboundary`.
`Lib.Cartier.Period.Complex` builds on these, and `Lib.Cartier.Period.Cocycle` proves the exactness.

Reference: Tate, Rigid analytic spaces, 1971, Thm 8.2; Bosch, Güntzer, Remmert, Non-Archimedean
Analysis, 1984.
-/

open Filter Module Set

variable {k A L M ι σ : Type} [CommRing k] [CommRing A] [Field L] [Algebra k L]
  [AddCommGroup M] [Module A M] {S : Set L}

namespace Cech

/-! ### Induction over covers by two parts -/

variable (k) in
/-- The finite sets `B i` with `i ∈ 𝒢` cover the open set `S`: every valuation ring over `k` that
contains `S` contains one of them. -/
def IsCover (S : Set L) (B : ι → Finset L) (𝒢 : Set ι) : Prop :=
  ∀ W : ValuationSubring L, W.IsOver k → S ⊆ W → ∃ i ∈ 𝒢, (B i : Set L) ⊆ W

/-- **Local–global principle for Laurent covers.** Suppose that a property `Q` of open sets holds on
`T` whenever it holds on the three parts of `T` where some `f ≠ 0`, where `f⁻¹` and where both are
regular. If `Q` holds on all open sets inside a member of a cover of `S`, then `Q S` holds. -/
theorem IsCover.laurent_induction {B : ι → Finset L} {𝒢 : Set ι} (cover : IsCover k S B 𝒢)
    {Q : Set L → Prop}
    (glue : ∀ T, ∀ f ≠ 0, Q (insert f T) → Q (insert f⁻¹ T) → Q (insert f (insert f⁻¹ T)) → Q T)
    (near : ∀ i ∈ 𝒢, ∀ T, (B i : Set L) ⊆ Algebra.adjoin k T → Q T) : Q S := by
  -- Otherwise finitely many functions `Φ` cut out a part `T Φ` on which `Q` fails.
  classical
  by_contra fails
  have part (Φ : Finset Lˣ) : ∃ T ⊇ S, ¬Q T ∧ ∀ f ∈ Φ, f.1 ∈ T ∨ f.1⁻¹ ∈ T := by
    refine Φ.induction_on ⟨S, subset_rfl, fails, by simp⟩ fun f Φ _ ⟨T, le, fails, sides⟩ ↦ ?_
    -- It fails on one of the three parts for a further function.
    obtain side | side | side :
        ¬Q (insert f.1 T) ∨ ¬Q (insert f.1⁻¹ T) ∨ ¬Q (insert f.1 (insert f.1⁻¹ T)) := by
      grind [glue T f f.ne_zero]
    all_goals exact ⟨_, by grind, side, by grind⟩
  choose T le fails sides using part
  -- Along an ultrafilter the parts shrink to a valuation ring `P`.
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset Lˣ))
  let P : Subalgebra k L :=
    { carrier := {a | ∀ᶠ Φ in 𝒰, a ∈ Algebra.adjoin k (T Φ)}
      mul_mem' ha hb := hb.mp (ha.mono fun _ ↦ Subalgebra.mul_mem _)
      add_mem' ha hb := hb.mp (ha.mono fun _ ↦ Subalgebra.add_mem _)
      algebraMap_mem' a := .of_forall fun _ ↦ algebraMap_mem _ a }
  have point (f : L) : f ∈ P ∨ f⁻¹ ∈ P := by
    obtain rfl | ⟨f, rfl⟩ := GroupWithZero.eq_zero_or_unit f
    · simp
    have mem : ∀ᶠ Φ : Finset Lˣ in 𝒰, f ∈ Φ := Ultrafilter.of_le _ (eventually_finset_mem_atTop f)
    exact 𝒰.eventually_or.1 <| mem.mono fun Φ hf ↦
      (sides Φ f hf).imp (Algebra.subset_adjoin ·) (Algebra.subset_adjoin ·)
  -- A member of the cover around `P` contains some part.
  obtain ⟨i, hi, around⟩ := cover ⟨P.toSubring, point⟩ P.algebraMap_mem
    fun _ ha ↦ .of_forall fun Φ ↦ Algebra.subset_adjoin (le Φ ha)
  obtain ⟨Φ, inside : (B i : Set L) ⊆ Algebra.adjoin k (T Φ)⟩ :=
    ((B i).eventually_all.2 around).exists
  exact fails Φ (near i hi _ inside)

/-- The map `d` is exact on the subgroup `P`: each member of `P` that it kills is the image of a
member of `P`. -/
def IsExactOn (d : M →+ M) (P : AddSubgroup M) : Prop := P ⊓ d.ker ≤ P.map d

/-- **Mayer–Vietoris.** Let `d` have square zero and preserve the subgroups `P` and `Q`. If it is
exact on `P`, `Q` and `P + Q`, it is exact on `P ∩ Q`. -/
theorem IsExactOn.inf {d : M →+ M} (square : ∀ α, d (d α) = 0) {P Q : AddSubgroup M}
    (P_stable : ∀ α ∈ P, d α ∈ P) (Q_stable : ∀ α ∈ Q, d α ∈ Q) (P_exact : IsExactOn d P)
    (Q_exact : IsExactOn d Q) (sup_exact : IsExactOn d (P ⊔ Q)) : IsExactOn d (P ⊓ Q) := by
  -- Primitives `β ∈ P` and `β' ∈ Q` differ by some `d (α + α')`, so `β - d α = β' + d α'` lies in
  -- both groups.
  intro γ ⟨⟨in_P, in_Q⟩, closed⟩
  obtain ⟨β, β_mem, β_eq : d β = γ⟩ := P_exact ⟨in_P, closed⟩
  obtain ⟨β', β'_mem, β'_eq : d β' = γ⟩ := Q_exact ⟨in_Q, closed⟩
  have difference : β - β' ∈ P ⊔ Q := sub_mem (P.mem_sup_left β_mem) (P.mem_sup_right β'_mem)
  obtain ⟨δ, δ_mem, δ_eq : d δ = β - β'⟩ := sup_exact ⟨difference, by simp [β_eq, β'_eq]⟩
  obtain ⟨α, α_mem, α', α'_mem, rfl⟩ := AddSubgroup.mem_sup.1 δ_mem
  have agree : β - d α = β' + d α' := by
    rw [map_add] at δ_eq
    linear_combination (norm := abel) -δ_eq
  have left : β - d α ∈ P := sub_mem β_mem (P_stable α α_mem)
  have right : β - d α ∈ Q := agree ▸ add_mem β'_mem (Q_stable α' α'_mem)
  exact ⟨β - d α, ⟨left, right⟩, by rw [map_sub, square, sub_zero, β_eq]⟩

/-! ### Functions on words -/

/-- The coboundary for an operator `d` and operators `T s` attached to the letters `s`. It takes a
function `γ` on words to `l ↦ ∑ᵢ (-1)^i T lᵢ (γ (l without lᵢ)) + (-1)^q d (γ l)`, where
`l = [l₀, …, l_{q-1}]`. With `d = 0` and partial derivatives `T s` this is the exterior derivative.
With all `T s = 1` it is the total differential of the Čech cochains with values in `(M, d)`. -/
def coboundary : End A M × (σ → End A M) →ₗ[A] End A (List σ → M) where
  toFun := fun (d, T) ↦
    .pi <| List.rec (d ∘ₗ .proj []) fun s l value ↦ T s ∘ₗ .proj l - value ∘ₗ .funLeft A M (s :: ·)
  map_add' _ _ := by
    ext γ l : 2
    induction l generalizing γ <;> simp_all [add_sub_add_comm]
  map_smul' _ _ := by
    ext γ l : 2
    induction l generalizing γ <;> simp_all [smul_sub]

section Words

variable {d : End A M} {T : σ → End A M} {γ : List σ → M} {l : List σ}

@[simp] theorem coboundary_nil : coboundary (d, T) γ [] = d (γ []) := rfl

@[simp] theorem coboundary_cons (s : σ) :
    coboundary (d, T) γ (s :: l) = T s (γ l) - coboundary (d, T) (fun l ↦ γ (s :: l)) l := rfl

/-- For `d = 0` and a nonempty word given as a tuple, the coboundary is the alternating sum over the
omitted index. -/
theorem coboundary_ofFn {m : ℕ} (w : Fin (m + 1) → σ) : coboundary (0, T) γ (List.ofFn w) =
    ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • T (w i) (γ (List.ofFn (w ∘ i.succAbove))) := by
  induction m generalizing γ with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, coboundary_cons, ih, Fin.sum_univ_succ (n := m + 1)]
    simp [pow_succ, sub_eq_add_neg, Function.comp_def]

/-- The value of a coboundary on `l` lies in a subgroup that contains the images, under the
operators, of the values of `γ` on all words in the letters of `l`. -/
theorem coboundary_mem {N : AddSubgroup M} (mem : ∀ l' ⊆ l, d (γ l') ∈ N ∧ ∀ s, T s (γ l') ∈ N) :
    coboundary (d, T) γ l ∈ N := by
  induction l generalizing γ with
  | nil => exact (mem [] (.refl _)).1
  | cons s l ih =>
    exact sub_mem ((mem l (by simp)).2 s) (ih fun _ le ↦ mem _ (List.cons_subset_cons s le))

/-- **Leibniz rule.** Relations `d₁ f = f d + d'` and `T₁ s f = f T s + T' s` between the operators
and a map `f` on the values pass to the coboundaries. Here `d'` and `T' s` may be linear over
another ring, as when `f` multiplies by a function and the other operators are derivations. -/
theorem coboundary_comp {A' : Type} [CommRing A'] [Module A' M] {d' : End A' M} {T' : σ → End A' M}
    {d₁ : End A M} {T₁ : σ → End A M} (f : End A M)
    (hd : ∀ x, d₁ (f x) = f (d x) + d' x)
    (hT : ∀ s x, T₁ s (f x) = f (T s x) + T' s x) :
    coboundary (d₁, T₁) (f ∘ γ) = f ∘ coboundary (d, T) γ + coboundary (d', T') γ := by
  ext l
  induction l generalizing γ with
  | nil => exact hd _
  | cons s l ih =>
    show T₁ s (f (γ l)) - coboundary (d₁, T₁) (f ∘ fun l ↦ γ (s :: l)) l = _
    simp [hT, ih, add_sub_add_comm]

/-- The coboundary has square zero if `d` has and the operators commute. -/
theorem coboundary_coboundary (d_d : ∀ x, d (d x) = 0) (hd : ∀ s x, d (T s x) = T s (d x))
    (hT : ∀ s t x, T s (T t x) = T t (T s x)) : coboundary (d, T) (coboundary (d, T) γ) = 0 := by
  ext l
  induction l generalizing γ with
  | nil => exact d_d _
  | cons s l ih =>
    -- Fixing the first letter is a homotopy between the coboundary and `T s`, and these commute.
    have homotopy : (fun l ↦ coboundary (d, T) γ (s :: l)) =
        T s ∘ γ - coboundary (d, T) fun l ↦ γ (s :: l) := rfl
    have comm : coboundary (d, T) (T s ∘ γ) = T s ∘ coboundary (d, T) γ + coboundary (A := A) 0 γ :=
      coboundary_comp _ (by simp [hd]) (by simp [hT s])
    rw [coboundary_cons, homotopy]
    simp [ih, comm]

end Words

end Cech
