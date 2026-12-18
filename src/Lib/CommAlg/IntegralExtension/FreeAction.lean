import Lib.CommAlg.Etale.Away
import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.CommAlg.IntegralExtension.DualBases

/-!
# Free actions are formally étale

This file extends to compact groups, with formally étale in place of étale, the theorem that a ring
on which a finite group acts without inertia is étale over its invariants. A compact group `G` acts
on a ring `B`, and each map `g ↦ g • b` is locally constant. A point, that is a ring map `f` from
`B` to a field, is *without inertia* if every `g` with `f ∘ g = f` acts trivially on `B`.

Let no point have inertia. The ring `B` is the union of the invariants of the pointwise stabilisers
of finite sets. These have dual bases for the trace, so they are étale over the invariants of `G`.
Hence `B` is formally étale over these invariants (`Algebra.formallyEtale_of_inertia_eq_bot`), and
over each subring from which they arise by inverting one element
(`Subring.formallyEtale_of_inertia_eq_bot`). This is applied to rings of functions on a tower of
integral models (`Lib.Hermitian.IntegralModel.WronskianChart`,
`New.Period.IntegralModel.EtaleTower`).

Reference: for finite groups, Stacks Project, tag 0BST (Lemma 58.12.4); Grothendieck et al., SGA 1,
1971, Exp. V, Cor. 2.3, 2.4.
-/

open MulAction TensorProduct

variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [MulSemiringAction G B]

/-- A directed union of formally étale subalgebras is formally étale. -/
theorem Algebra.FormallyEtale.of_directed {ι : Type} {S : ι → Subalgebra A B}
    (etale : ∀ i, FormallyEtale A (S i)) (directed : Directed (· ≤ ·) S) (mem : ∀ b, ∃ i, b ∈ S i) :
    FormallyEtale A B := by
  -- Lifts along a square-zero ideal exist on each subalgebra and are unique there, so they glue.
  have := (mem 0).nonempty
  choose i mem using mem
  refine iff_comp_bijective.mpr fun C _ _ I hI ↦ ?_
  have bijective (j) := comp_bijective A (S j) I hI
  refine ⟨fun f g hfg ↦ AlgHom.ext fun b ↦ ?_, fun f ↦ ?_⟩
  · have agree : f.comp (S (i b)).val = g.comp (S (i b)).val :=
      (bijective _).injective congr(($hfg).comp _)
    exact congr($agree ⟨b, mem b⟩)
  · choose lift lift_eq using fun j ↦ (bijective j).surjective (f.comp (S j).val)
    have compatible (j l) (le : S j ≤ S l) : lift j = (lift l).comp (Subalgebra.inclusion le) := by
      apply (bijective j).injective
      rw [← AlgHom.comp_assoc, lift_eq, lift_eq]
      rfl
    let g := Subalgebra.iSupLift S directed lift compatible ⊤ fun b _ ↦ le_iSup S _ (mem b)
    have value (b) : g (toTop b) = lift _ ⟨b, mem b⟩ := Subalgebra.iSupLift_of_mem ..
    exact ⟨g.comp toTop, AlgHom.ext fun b ↦ by simpa [value] using congr($(lift_eq _) ⟨b, mem b⟩)⟩

variable [TopologicalSpace G] [CompactSpace G]
  (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b)
include locallyConstant

/-- **Free actions are formally étale.** Let no point of `B` have inertia, in the sense of the head
of this file, and let `B` be integral over the invariants `A`. Then `B` is formally étale over
`A`. -/
theorem Algebra.formallyEtale_of_inertia_eq_bot [FaithfulSMul A B] [SMulCommClass G A B]
    [IsInvariant A B G] [Algebra.IsIntegral A B] (free : ∀ (K : Type) [Field K] (f : B →+* K)
      (g : G), (∀ b, f (g • b) = f b) → ∀ b : B, g • b = b) : FormallyEtale A B := by
  -- The ring `B` is the directed union of the invariants `E s` of the groups `H s` that fix a
  -- finite set `s`. It is enough that each `E s` is étale over `A`.
  classical
  let H (s : Finset B) := stabilizer G ((↑) : s → B)
  let E (s) := FixedPoints.subalgebra A B (H s)
  have monotone : Monotone E := fun s t le e he g ↦
    he ⟨g, funext fun z ↦ congrFun g.2 ⟨z, le z.2⟩⟩
  have cover (b) : ∃ s, b ∈ E s := ⟨{b}, fun g ↦ congrFun g.2 ⟨b, by simp⟩⟩
  refine .of_directed (fun s ↦ ?_) monotone.directed_le cover
  -- The group `H s` is open, so the embedding of `E s` has finitely many conjugates.
  have constant : IsLocallyConstant fun g : G ↦ g • ((↑) : s → B) :=
    (LocallyConstant.unflip fun z : s ↦ ⟨_, locallyConstant z⟩).isLocallyConstant
  have fixed : H s ≤ stabilizer G ⇑(E s).val := fun g hg ↦ funext fun e ↦ e.2 ⟨g, hg⟩
  -- What fixes `E s` modulo a prime `𝔮` lies in `H s`, as the point `f` of `𝔮` has no inertia.
  have fixes (𝔮 : Ideal B) (_ : 𝔮.IsPrime) (g : G) (congruent : ∀ e : E s, g • e.1 - e ∈ 𝔮) :
      g • ⇑(E s).val = (E s).val := by
    let f := algebraMap B 𝔮.ResidueField
    have inertia : 𝔮.inertia G ≤ H s := fun h hh ↦
      have keeps (c) : f (h • c) = f c :=
        (RingHom.sub_mem_ker_iff f).1 (𝔮.ker_algebraMap_residueField.ge (hh c))
      funext fun z ↦ free _ f h keeps z
    exact fixed <| 𝔮.mem_of_inertia_le locallyConstant (constant.isClosed_fiber _) inertia
      fun e he ↦ congruent ⟨e, he⟩
  exact (MulSemiringAction.finite_and_etale Subtype.val_injective
    (finite_orbit_of_stabilizer_le fixed constant.range_finite) fixes).2.formallyEtale

/-- Let `S` be a `G`-stable subring on which each `g` that fixes a point `S → K` acts trivially. Let
the ring of invariants of `S` be `R[1 / w]`: the subring `R` consists of invariants, `w ∈ R` is a
unit of `S`, and its powers take each invariant into `R`. Then `S` is formally étale over `R`. -/
theorem Subring.formallyEtale_of_inertia_eq_bot {R S : Subring B} [IsInvariantSubring G S]
    (free : ∀ (K : Type) [Field K] (f : S →+* K) (g : G), (∀ b, f (g • b) = f b) →
      ∀ b : S, g • b = b) (le : R ≤ S) (invariant : ∀ (g : G) (a : R), g • a.1 = a) {w : R}
    (unit : IsUnit (inclusion le w))
    (fraction : ∀ b ∈ S, (∀ g : G, g • b = b) → ∃ m : ℕ, w ^ m * b ∈ R) :
    (inclusion le).FormallyEtale := by
  -- Orbits are finite, so `S` is integral over the ring `A` of invariants.
  replace locallyConstant (b : S) : IsLocallyConstant fun g : G ↦ g • b :=
    .desc _ Subtype.val (locallyConstant b) Subtype.val_injective
  let A := FixedPoints.subalgebra ℤ S G
  have : Algebra.IsIntegral A S := Algebra.IsInvariant.isIntegral_of_finite_orbit G
    fun c ↦ (locallyConstant c).range_finite
  -- Hence `w` is a unit of `A`, and `A = R[1 / w]`.
  let φ := (inclusion le).codRestrict A fun a g ↦ Subtype.ext (invariant g a)
  replace unit : IsUnit (φ w) := .of_map (algebraMap A S) _ unit
  have lower : φ.FormallyEtale := .of_fractions (fun _ _ eq ↦ Subtype.ext congr($eq.1.1)) fun b ↦
    have ⟨m, mem⟩ := fraction b b.1.2 (congrArg Subtype.val <| b.2 ·)
    ⟨⟨_, mem⟩, w ^ m, unit.pow m, mul_comm ..⟩
  exact lower.comp (RingHom.formallyEtale_algebraMap.2
    (Algebra.formallyEtale_of_inertia_eq_bot locallyConstant free))
