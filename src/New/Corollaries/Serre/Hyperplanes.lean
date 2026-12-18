import Lib.Group.Dickson
import New.Corollaries.Serre.Abel.Weight

/-!
# Hyperplanes through a space of matrices that carry a line to a line

This file has the linear algebra that puts a small Galois image, in the proof of Serre uniformity,
into a few hyperplanes of `M₂(𝔽_p)`; `Intersection` takes a Borcherds input and an auxiliary
function for each of them. By Dickson's classification (`Dickson.exists_line_orbit_card_le`, applied
in `Intersection`) a subgroup of `GL₂(𝔽_p)` that does not contain `SL₂(𝔽_p)` moves some line over an
extension field of `𝔽_p` to at most `12` lines `ℓ`; the worst case is that of the vertices of an
icosahedron. So the Galois matrices between two conjugates lie in at most `12` spaces of matrices
over `𝔽_p`, each of which carries a line into a line (`CarriesLine`, and `exists_carriesLine_mem` in
`Intersection`). Hyperplanes are written `ψ^⊥` for the pairing `⟨X, ψ⟩ = tr (X adj ψ)`
(`detPairing`), the polar form of the determinant.

Main result (`exists_orthogonal`): for a space `V` that carries a line into a line and a matrix
`X`, there is `ψ ≠ 0` with `V ⊆ ψ^⊥`, with `X ∉ ψ^⊥` if `X ∉ V`, and with `X ∉ 𝔽_p ψ` if `X` is
invertible. For an invertible `X ∉ V` the auxiliary function of `ψ` then has a low order at the
image of `X`. If an invertible `X` lies in `V`, `SmallIsogenyReflection` cuts out smaller spaces
that do not contain `X`.
-/

open Matrix Modular
open scoped Matrix.Module MatrixGroups LinearAlgebra.Projectivization Classical

namespace Serre

variable {p : ℕ} [Fact p.Prime] {A : MatMod p} {V : Submodule (ZMod p) (MatMod p)}

/-! ### Hyperplanes -/

/-- Every linear form on `M₂(𝔽_p)` is the pairing with some `ψ`. -/
theorem detPairing_surjective : Function.Surjective (detPairing (p := p)) := fun f ↦ by
  refine ⟨adjugate (of fun i j ↦ f (single j i 1)), Matrix.ext_linearMap _ fun i j ↦ ?_⟩
  ext
  simp [detPairing_apply, adjugate_adjugate', trace_single_mul]

/-! ### Matrices that carry a line to a line

A matrix `A` over `𝔽_p` (`MatMod p`) acts on vectors over an extension field `k` by the usual
product, written `A • v` (the scope `Matrix.Module`). Lines are points `ℓ` of the projective line
over `k`. -/

/-- The space `V` of matrices over `𝔽_p` *carries a line into a line*: over some extension field
`k`, all its matrices map one line `x` into one line `ℓ`. Examples with `x = ℓ` are a Borel algebra,
for `ℓ` defined over `𝔽_p`, and a non-split Cartan algebra, for `ℓ` defined over the quadratic
extension only. -/
def CarriesLine (V : Submodule (ZMod p) (MatMod p)) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : Algebra (ZMod p) k) (x ℓ : ℙ k (Fin 2 → k)),
    ∀ A ∈ V, A • x.rep ∈ ℓ.submodule

variable {k : Type*} [Field k] [Algebra (ZMod p) k] {v : Fin 2 → k} {ℓ : ℙ k (Fin 2 → k)}

theorem smul_ne_zero_of_det_ne_zero (hA : A.det ≠ 0) (hv : v ≠ 0) : A • v ≠ 0 :=
  ((isUnit_iff_isUnit_det A).2 hA.isUnit).smul_eq_zero.not.2 hv

/-- Some traceless matrix moves `v ≠ 0` off the line `ℓ`. -/
theorem exists_trace_eq_zero_smul_notMem (hv : v ≠ 0) :
    ∃ Z : MatMod p, Z.trace = 0 ∧ Z • v ∉ ℓ.submodule := by
  -- Otherwise the images `(v₁, 0)`, `(0, v₀)` and `(v₀, -v₁)` of `v` are all proportional.
  by_contra! line
  simp only [ℓ.submodule_eq, Submodule.mem_span_singleton] at line
  obtain ⟨a, upper⟩ := line !![0, 1; 0, 0] (by simp)
  obtain ⟨b, lower⟩ := line !![0, 0; 1, 0] (by simp)
  obtain ⟨c, diagonal⟩ := line !![1, 0; 0, -1] (by simp)
  simp [funext_iff] at upper lower diagonal hv
  grind

/-- **A hyperplane through `V` that avoids `X`.** Let `V` be a space of matrices that carries a line
into a line, and let `X` be any matrix. Then there is `ψ ≠ 0` with `V ⊆ ψ^⊥`, such
that `X ∈ ψ^⊥` implies `X ∈ V`, and `X ∈ 𝔽_p ψ` implies `det X = 0`. In `Intersection`, `X` is the
reduction of an isogeny to the point of evaluation, and `V` is one of the spaces of
`exists_carriesLine_mem` or `exists_subspaces_notMem`. The weights `isogenyWeight` vanish off `ψ^⊥`
and `𝔽_p ψ`, so the auxiliary function has a low order at that point if `X` avoids both. -/
theorem exists_orthogonal (carries : CarriesLine V) (X : MatMod p) :
    ∃ ψ ≠ 0, V ≤ (detPairing ψ).ker ∧ (detPairing ψ X = 0 → X ∈ V) ∧
      (X ∈ ZMod p ∙ ψ → X.det = 0) := by
  -- Some `A` is not in `V`, and orthogonal to `X` if `X` is invertible: take `Z X` with `Z`
  -- traceless.
  obtain ⟨k, _, _, x, ℓ, carries⟩ := carries
  obtain ⟨A, hA, orthogonal⟩ : ∃ A ∉ V, X.det ≠ 0 → detPairing X A = 0 := by
    by_cases singular : X.det = 0
    · obtain ⟨Z, -, moves⟩ := exists_trace_eq_zero_smul_notMem (p := p) x.rep_ne_zero
      exact ⟨Z, mt (carries _) moves, by simp [singular]⟩
    obtain ⟨Z, traceless, moves⟩ : ∃ Z : MatMod p, Z.trace = 0 ∧ Z • X • x.rep ∉ ℓ.submodule :=
      exists_trace_eq_zero_smul_notMem (smul_ne_zero_of_det_ne_zero singular x.rep_ne_zero)
    exact ⟨Z * X, mt (carries _) (by rwa [← mul_smul] at moves), fun _ ↦ by
      simp [detPairing_apply, mul_assoc, mul_adjugate, traceless]⟩
  -- Let the linear form `f` vanish on `V`, but not at `A`, and not at `X` unless `X ∈ V`.
  obtain ⟨f, contains, ne_zero, misses⟩ :
      ∃ f : Module.Dual (ZMod p) (MatMod p), V ≤ f.ker ∧ f A ≠ 0 ∧ (f X = 0 → X ∈ V) := by
    -- If `f` separates `A` from `V` and `g` separates `X`, then `f`, `g` or `f + g` separates both.
    obtain ⟨f, hf, f_le⟩ := V.exists_le_ker_of_notMem hA
    by_cases! misses : f X = 0 → X ∈ V
    · exact ⟨f, f_le, hf, misses⟩
    obtain ⟨g, hg, g_le⟩ := V.exists_le_ker_of_notMem misses.2
    by_cases zero : g A = 0
    · exact ⟨f + g, fun B hB ↦ by simp_all [IsConcreteLE.le_iff], by simp [*]⟩
    · exact ⟨g, g_le, zero, (absurd · hg)⟩
  obtain ⟨ψ, rfl⟩ := detPairing_surjective f
  refine ⟨ψ, fun zero ↦ ne_zero (by simp [zero]), contains, misses, ?_⟩
  -- A multiple of `ψ` that is orthogonal to `A` is zero.
  intro mem
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 mem
  by_contra invertible
  obtain rfl : t = 0 := by simpa [ne_zero] using orthogonal invertible
  simp at invertible

end Serre
