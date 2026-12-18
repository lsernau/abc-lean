import New.Period.ToralLift.SmallLift
import New.Period.Display.HasReductionAt

/-!
# Lifts in isogeny classes modulo `p`

This is the main file of the folder, for the step Large orbits (step 16). It proves a weaker
analogue, with bounds, of Deuring's and Kisin's CM lifts: at a large split prime `p` of good
reduction (`DeRhamPrime`), a point over `𝔽_p` of a Shimura variety with a quasi-split group lifts,
up to isogeny, to one that a rational torus of small denominator fixes. The torus need not be
maximal, so the lift is not shown to be a CM point. Let `y` reduce at the place `v` over `p` to a
point over `𝔽_p`, with Frobenius `u ∈ T.K ≤ Aut(𝔤 ⊗ ℤ̂)` on level structures (`HasReductionAt`). A
place `w` over `l ≠ p` reads the `l`-adic logarithm of `u` in `𝔤_ℂ` as `X = T.logAt w u`. A lift `L`
(`ToralLift`) records a point `x`, a rational torus that fixes it, and, in place of the isogeny, two
consequences of it: zeros of forms transfer from `x` to `y`, and the torus is carried to
`L.torusAt w ≤ 𝔤_ℂ`. Its *size* bounds `p` and the denominators of the transfer and of the
centraliser of the torus.

The *torus of `X`* is the space of the `z` with `ad z` a polynomial in `ad X` (`polynomialsIn`). It
can be smaller than a Cartan subalgebra through `X`: for `diag (1, 0, -1)` in `𝔰𝔩₃` it is a line.
* `HasReductionAt.exists_torusAt_eq_polynomialsIn`: some lift has the torus of `X` as its torus at
  all places off `p`. No bound is given. `GaloisImage.CompatibleSystem` uses it to compare different
  `l`.
* `HasReductionAt.exists_toralLift`: central gradings at all split places off `p` give a small lift
  (`SmallLift`). `Denominator.Torus.Existence` uses it too.
* `HasReductionAt.exists_logAt_mem_torusAt`, the main theorem: let the tower be quasi-split with
  bounded constants (`IsBoundedQuasiSplit σ τ s`), and let `p ≤ τ s`. Then the torus of some lift of
  size at most `τ (s + 2500)` contains `X`, so the torus of `X`. This bounds the denominators of its
  cocharacters (`GaloisImage.Frobenius`) and starts the constructions in `Denominator`.
-/

open Matrix Submodule

namespace HermitianDatum.CongruenceTower

open DeRhamPrime PrimeFieldPoint

variable {n p : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {y : Fin n → ℝ} {u : T.K}

/-- Let the tower satisfy `IsBoundedQuasiSplit σ τ s`, and let `L` be a lift of `y` (`ToralLift`) of
size at most `2 ^ τ s`. At each split place (`AtSplitPlaces`) at which the torus of `L` contains
`log u` there is a *grading* `ν`, the derivative of a cocharacter: `ad ν` is diagonalisable with
integer eigenvalues. It is defined over `ℤ_l`, fixed by `u`, commutes with the centraliser of
`log u`, and has the same torus as `log u`. This is `IsCentralGrading`, in which `ad ν` also has to
commute with a given rational matrix; the matrix `0` asks for nothing. For an ordinary elliptic
curve `l` splits in `ℚ(π)`, and `ν` is diagonal in a basis of eigenvectors of Frobenius. Many primes
up to `τ (s + 121)` have a split place, while `τ s` is the logarithm of the bound for the size. This
drives the descent in `exists_logAt_mem_torusAt`, and `Denominator.Torus.Existence` starts from
these gradings. -/
theorem ToralLift.atSplitPlaces_isCentralGrading (L : T.ToralLift y)
    (hT : T.IsBoundedQuasiSplit σ τ s) (size_le : L.size ≤ 2 ^ τ s) :
    τ.AtSplitPlaces (s + 101) fun w ↦ T.logAt w.v u ∈ L.torusAt w.v →
      ∃ ν, T.IsCentralGrading w.v u ν 0 (D.polynomialsIn (D.ad ℂ (T.logAt w.v u))) := by
  -- Take a grading `ν` that generates the same algebra as `log u`. It lies in the torus, which
  -- splits over `ℤ_l`.
  refine (L.atSplitPlaces_cocharacters_mem_padicInt hT size_le).mono le_rfl ?_
  rintro ⟨l, w⟩ split log_mem
  have semisimple : Module.End.IsSemisimple (D.ad ℂ (T.logAt w u)).mulVecLin :=
    L.isSemisimple _ log_mem
  obtain ⟨ν, graded, same, ker_eq : D.kerAd ν = D.kerAd (T.logAt w u)⟩ :=
    D.isKilling.exists_isBoundedGrading semisimple
  have mem : ν ∈ D.polynomialsIn (D.ad ℂ (T.logAt w u)) := same.le (D.self_mem_polynomialsIn ν)
  have integral : ∀ i, ν i ∈ w.padicInt :=
    split ν (graded.mem_cocharacters (L.polynomialsIn_le_torusAt _ log_mem mem))
  -- `ad ν` is a polynomial in `ad (log u)`, so in `u`: hence `u` fixes `ν`.
  have mem_action : ν ∈ D.polynomialsIn (w.actionAt u).1 :=
    D.polynomialsIn_mono (logAt_mem_polynomialsIn u) mem
  exact ⟨ν, {
    isBoundedGrading := graded
    mem_padicInt := integral
    fixes := D.isKilling.mulVec_eq_of_ad_mem_adjoin (actionAt_mem_autGroup w u) rfl mem_action
    polynomialsIn_eq := by rw [LieLattice.polynomialsIn, same]
    logAt_mem := D.self_mem_polynomialsIn _
    mem_commutant := by simp [LieLattice.mem_commutant]
    le_kerAd := inf_le_of_right_le ker_eq.ge }⟩

namespace HasReductionAt

variable [Fact p.Prime] {v : PadicPlace p} (lifts : T.HasReductionAt v y u)
include lifts

/-- **The Frobenius torus is rational.** There is a lift at `p` (`ToralLift`: a point fixed by a
torus over `ℚ`, with an automorphism of `𝔤 ⊗ 𝔸_f` and a transfer of zeros of forms to `y` in place
of an isogeny) whose torus, carried by that automorphism at any place off `p` (`torusAt`), is the
space of the `z` with `ad z` a polynomial in `ad (log u)`. No bound on the size is
stated. For an ordinary elliptic curve this is the torus of `ℚ(π)`, `π` the Frobenius, at the
canonical lift. -/
theorem exists_torusAt_eq_polynomialsIn : ∃ L : T.ToralLift y, L.p = p ∧ ∀ (l : ℕ) [Fact l.Prime]
    (w : PadicPlace l), l ≠ p → L.torusAt w = D.polynomialsIn (D.ad ℂ (T.logAt w u)) := by
  -- Lift the reduction `B` along a torus through Frobenius and the trivial self-isogeny.
  obtain ⟨canonical, good, _, R, mem, ⟨B : R.PrimeFieldPoint ⟨y, mem⟩ u⟩⟩ :=
    lifts.exists_primeFieldPoint
  obtain ⟨L⟩ : Nonempty (B.RationalLift _) := IsSelfIsogeny.one.nonempty_rationalLift
  -- A power of Frobenius is rational on the lift; its torus is that of `log u`.
  obtain ⟨G, p_eq, torus_eq, -⟩ :=
    L.frobeniusForm.exists_toralLift_torusAt_eq
      (localPart_two_mem (pow_mem B.mem_K L.f)) L.b.pos L.transfersVanishing
  refine ⟨G, p_eq, fun l _ w ne ↦ ?_⟩
  calc G.torusAt w
      = D.polynomialsIn (w.actionAt (B.descentDatum ^ L.f).1).1 := torus_eq l w ne
    _ = D.polynomialsIn (D.ad ℂ (T.logAt w u)) := by
      rw [LieLattice.polynomialsIn, L.adjoin_frobenius_pow ne]

/-- **Small lifts from central gradings.** Let `y` reduce to a point over `𝔽_p`, with Frobenius `u`.
Let the tower satisfy `IsBoundedQuasiSplit` at the index `s` (`hT`), and let `τ s` bound `p` (`hp`)
and the denominator (`den`) of a rational matrix `A` that commutes with `ad y` and has bounded norm
(`hA`). At every split place `w` off `p` let a central grading generate `S w` (`gradings`).

Then `y` has a toral lift at `p` of size at most `τ (s + 2200)`; the offset counts steps of the
scale and is not sharp. At each place off `p` its torus contains `log u`, and each `z` in it
commutes with `log u` and has `ad z` commuting with `A`. At some place `w` off `p` it contains
`S w`. This file does not use the last clause. In `Denominator.Torus.Existence`, where `A` projects
onto a subalgebra `V`, the space `S w` is the centraliser of `log u` in `V_ℂ`; so the torus of the
lift is all of this centraliser. -/
theorem exists_toralLift (hT : T.IsBoundedQuasiSplit σ τ s) (hp : p ≤ τ s) {A}
    (hA : D.IsHodgeMatrix A y) (den : A.den ≤ τ s)
    {S : PadicPlace.WithPrime → Submodule ℂ (Fin n → ℂ)}
    (gradings : τ.AtSplitPlaces s fun w ↦ w.l ≠ p → ∃ ν, T.IsCentralGrading w.v u ν A (S w)) :
    ∃ L : T.ToralLift y, L.size ≤ τ (s + 2200) ∧ L.p = p ∧
      (∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), l ≠ p → T.logAt w u ∈ L.torusAt w ∧
        L.torusAt w ≤ D.commutant (A.map (↑)) ⊓ D.kerAd (T.logAt w u)) ∧
      ∃ w, w.l ≠ p ∧ S w ≤ L.torusAt w.v := by
  -- The torus is that of a self-isogeny `g` of the reduction `B`, with a small denominator `F`. The
  -- offsets of `s` count steps of the growth scale and are not sharp.
  obtain ⟨_, _, _, _, _, ⟨B⟩⟩ := lifts.exists_primeFieldPoint
  obtain ⟨g, self : B.IsSelfIsogeny g, keeps : g.1.1 ∈ FiniteAdele.centralizer A,
      ⟨F, ⟨F_pos, F_le : F ≤ τ (s + 2030)⟩, denominator : FiniteAdele.HasDenominator F g.1.1⟩,
      w, ne, log_mem : T.logAt w.v u ∈ S w, le : S w ≤ D.polynomialsIn (w.v.actionAt g.1).1⟩ :=
    B.exists_isSelfIsogeny_le_polynomialsIn hT hp hA den gradings
  -- At a lift `L` the map `g` and a power of Frobenius are rational maps `ε` and `δ`. As `log u`
  -- lies in the torus of `g` at `w`, `δ` is a polynomial in `ε`.
  obtain ⟨L⟩ := self.nonempty_rationalLift
  have polynomial : L.δ.1.1.map (↑) ∈ Algebra.adjoin ℂ {L.ε.1.1.map ((↑) : ℚ → ℂ)} :=
    (L.logAt_mem_iff ne).1 (le log_mem)
  have hecke : D.IsHecke F L.ε := L.isHecke F F_pos denominator
  -- So the isogeny to `L` has a small denominator, and the constant of the transfer of zeros is
  -- small.
  have b_le : L.b ≤ τ (s + 2095) :=
    L.b_le polynomial (hT.mono le_self_add) (by small) F_le hecke
  -- The toral lift `G` has the torus of `g` at all places off `p`; `p`, `b`, `F` bound its size.
  obtain ⟨G, p_eq, torus_eq : ∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), l ≠ p →
      G.torusAt w = D.polynomialsIn (w.actionAt g.1).1, bound⟩ :=
    L.form.exists_toralLift_torusAt_eq self.neat L.b.pos L.transfersVanishing
  have G_le : G.size ≤ τ (s + 2200) :=
    bound hecke (hT.discrLE.mono (by omega)) (by small) b_le (by small)
  have le_torus : S w ≤ G.torusAt w.v := le.trans (torus_eq _ _ ne).ge
  refine ⟨G, G_le, p_eq, fun l _ w' ne' ↦ ?_, w, ne, le_torus⟩
  rw [torus_eq l w' ne']
  -- The relation between `δ` and `ε` is rational, so it puts `log u` in the torus at `w'` too.
  exact ⟨(L.logAt_mem_iff ne').2 polynomial, self.polynomialsIn_le_commutant_inf_kerAd keeps ne'⟩

/-- **Main theorem: a small lift.** Let `y` reduce to a point over `𝔽_p`, with Frobenius `u`
(`lifts`). Let `τ s` bound `p`, and let the tower satisfy the standing hypothesis
`IsBoundedQuasiSplit` at the index `s`. Then `y` has a toral lift (`ToralLift`) at `p` of size at
most `τ (s + 2500)` whose torus at each place off `p` contains `log u`. The offset counts steps of
the scale and is not sharp. So `log u` is semisimple, and the torus of the
lift contains the torus of `log u` (`ToralLift.polynomialsIn_le_torusAt`). -/
theorem exists_logAt_mem_torusAt (hT : T.IsBoundedQuasiSplit σ τ s) (hp : p ≤ τ s) :
    ∃ L : T.ToralLift y, L.size ≤ τ (s + 2500) ∧ L.p = p ∧
      ∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), l ≠ p → T.logAt w u ∈ L.torusAt w := by
  -- The proof is a descent. The torus of a lift of size `F` splits at many primes `l` polynomial in
  -- `log F` and `τ s`. Values of a cocharacter there are Hecke operators that commute with
  -- Frobenius, two of them give a self-isogeny whose denominator is a bounded power of `l l'`, and
  -- the lift along it has size `(p log F) ^ O(1)` (`exists_toralLift`). So the least `F` is small.
  -- Take such a lift `L` of the least size `F`.
  obtain ⟨L₀, p_eq, eq⟩ := lifts.exists_torusAt_eq_polynomialsIn
  let containing (L : T.ToralLift y) := L.p = p ∧
    ∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), l ≠ p → T.logAt w u ∈ L.torusAt w
  obtain ⟨L, least⟩ : ∃ L, MinimalFor containing ToralLift.size L :=
    exists_minimalFor_of_wellFoundedLT containing _
      ⟨L₀, p_eq, fun l _ w ne ↦ (eq l w ne).ge (D.self_mem_polynomialsIn _)⟩
  -- A bound `F ≤ (p log F) ^ O(1)` suffices. So take any scale `ρ` with the exponents of `τ` in
  -- which `ρ s` bounds both `τ s` and `log F`. The way back to `τ` costs `100` steps.
  refine ⟨L, ?_, least.prop⟩
  refine GrowthScale.le_of_forall_card_divisors_le_imp_le hT.dimAbsorbs_ack_four
    fun ρ dim_eq (τ_le : τ s ≤ ρ s) (log_le : L.size ≤ 2 ^ ρ s) _ ↦ (?_ : L.size ≤ ρ (s + 2400))
  -- The torus splits at primes polynomial in `ρ s`, and its cocharacters there are gradings.
  have hρ : T.IsBoundedQuasiSplit σ ρ s := { hT with dim_eq := dim_eq.trans hT.dim_eq }
  have gradings : ρ.AtSplitPlaces (s + 200) fun w ↦ w.l ≠ p →
      ∃ ν, T.IsCentralGrading w.v u ν 0 (D.polynomialsIn (D.ad ℂ (T.logAt w.v u))) :=
    (L.atSplitPlaces_isCentralGrading hρ log_le).mono (by omega)
      fun w grading ne ↦ grading (least.prop.2 w.l w.v ne)
  -- From these the theorem on small lifts, with `A = 0`, makes a small lift `G` of this kind. As
  -- `F` is least, it is as small.
  obtain ⟨_, _, _, y_mem, -⟩ := L.exists_transfersVanishing
  have p_le : p ≤ ρ (s + 200) := by small [hp.trans τ_le]
  have hodge : D.IsHodgeMatrix 0 y := ⟨y_mem, by simp, by simp [LieLattice.killingNormSq]⟩
  obtain ⟨G, G_le, p_eq, contains, -⟩ :=
    lifts.exists_toralLift (hρ.mono le_self_add) p_le hodge (by simpa using ρ.one_le _) gradings
  calc L.size ≤ G.size := least.le ⟨p_eq, fun l _ w ne ↦ (contains l w ne).1⟩
    _ ≤ ρ (s + 2400) := G_le

end HasReductionAt

end HermitianDatum.CongruenceTower


