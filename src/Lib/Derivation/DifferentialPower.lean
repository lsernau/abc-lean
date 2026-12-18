import Mathlib

/-!
# Differential powers of an ideal

This file defines the order of vanishing along an ideal by means of derivatives. Let `R` be a
commutative algebra over a field `K`, `I` an ideal and `𝒯` a set of `K`-derivations of `R`. The
elements that lie in `I` together with their derivatives by members of `𝒯` form an ideal, the
differential square of `I` (`differentialSquare`). Its `j`-th iterate is the differential power of
order `j + 1`: the elements all of whose derivatives of order at most `j` lie in `I`.

For two commuting sets of derivations the order can be tested with one set after the other
(`iterate_differentialSquare_le`); this is used in
`New.Period.Translates.AuxiliaryForms.DiagonalJets`. A non-zero-divisor modulo `I` can be cancelled
(`mem_iterate_differentialSquare_of_mul`); this is used to show that covariant derivatives detect
the order of vanishing (`Lib.Derivation.Covariant`). For the ideal of a point of a hermitian domain
and the partial derivatives of a chart, the `j`-th iterate lies in the power `I ^ (j + 1)`
(`Lib.Automorphic.Holomorphic.VanishingIdeal`).
-/

namespace Derivation

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] {𝒯 𝒰 𝒱 : Set (Derivation K R R)}
  {I : Ideal R} {j : ℕ} {r u : R}

variable (𝒯 I) in
/-- The differential square of `I`: the ideal of the elements that lie in `I` together with their
derivatives by members of `𝒯`. The `j`-th iterate of this operation gives the elements all of whose
derivatives of order at most `j` lie in `I`. For the partial derivatives of a polynomial ring in
characteristic zero and the ideal of a point, it takes `I ^ j` to `I ^ (j + 1)` if `j > 0`. -/
def differentialSquare : Ideal R where
  carrier := {r | r ∈ I ∧ ∀ δ ∈ 𝒯, δ r ∈ I}
  add_mem' hr hs := ⟨add_mem hr.1 hs.1, fun δ hδ => by simpa using add_mem (hr.2 δ hδ) (hs.2 δ hδ)⟩
  zero_mem' := by simp
  smul_mem' s r hr := ⟨I.mul_mem_left s hr.1, fun δ hδ => by
    simpa using add_mem (I.mul_mem_left s (hr.2 δ hδ)) (I.mul_mem_right _ hr.1)⟩

@[simp]
theorem differentialSquare_empty : differentialSquare (∅ : Set (Derivation K R R)) = id := by
  ext
  simp [differentialSquare]

/-- Let `u` be a non-zero-divisor modulo `I`. If the derivatives of `u * r` of order at most `j` lie
in `I`, so do those of `r`. -/
theorem mem_iterate_differentialSquare_of_mul (cancel : ∀ r, u * r ∈ I → r ∈ I) :
    ∀ r, u * r ∈ (differentialSquare 𝒯)^[j] I → r ∈ (differentialSquare 𝒯)^[j] I := by
  -- Cancellation passes from an ideal `J` to its square, as `u δ(r) = δ(u r) - r δ(u)`.
  refine Function.Iterate.rec (fun J ↦ ∀ r, u * r ∈ J → r ∈ J) cancel ?_ j
  rintro J cancel r ⟨mem, derivatives⟩
  refine ⟨cancel r mem, fun δ hδ => cancel _ ?_⟩
  simpa using sub_mem (derivatives δ hδ) (J.mul_mem_right (δ u) (cancel r mem))

/-- Let the members of `𝒯` commute with those of `𝒰`, and let `𝒱` lie in the `K`-span of both. If
all `𝒰`-derivatives of order at most `j` of all `𝒯`-derivatives of `r` of order at most `j` lie in
`I`, so do all `𝒱`-derivatives of `r` of order at most `j`. -/
theorem iterate_differentialSquare_le (commute : ∀ δ ∈ 𝒯, ∀ ε ∈ 𝒰, ∀ r, δ (ε r) = ε (δ r))
    (subset : 𝒱 ⊆ Submodule.span K (𝒯 ∪ 𝒰)) :
    (differentialSquare 𝒯)^[j] ((differentialSquare 𝒰)^[j] I) ≤ (differentialSquare 𝒱)^[j] I := by
  -- The two squares commute: both composites say that `r`, `δ r`, `ε r` and `δ (ε r)` lie in `J`.
  have squares : Function.Commute (differentialSquare 𝒯) (differentialSquare 𝒰) := by
    intro J
    ext r
    change (_ ∧ _) ∧ (∀ δ ∈ 𝒯, _ ∧ _) ↔ (_ ∧ _) ∧ (∀ ε ∈ 𝒰, _ ∧ _)
    grind -- regroup the four conditions, with `δ (ε r) = ε (δ r)`
  -- One step of each kind gives one step for `𝒱`.
  have step : differentialSquare 𝒯 ∘ differentialSquare 𝒰 ≤ differentialSquare 𝒱 := by
    rintro J r ⟨hr, derivatives⟩
    refine ⟨hr.1, fun δ hδ => Submodule.span_induction (p := fun δ _ => δ r ∈ J) ?_ (zero_mem _)
      (fun _ _ _ _ => add_mem) (fun c _ _ => Submodule.smul_of_tower_mem _ c) (subset hδ)⟩
    rintro δ (hδ | hδ)
    · exact (derivatives δ hδ).1
    · exact hr.2 δ hδ
  have mono : Monotone (differentialSquare 𝒱) :=
    fun _ _ le _ hr => ⟨le hr.1, fun δ hδ => le (hr.2 δ hδ)⟩
  simpa [squares.comp_iterate] using mono.le_iterate_of_le step j I

end Derivation
