import WalkCalendar

namespace YuWeightedBurning

theorem delayFour_of_walk_capacity {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delay : maximumDelay w = 4) {a b : V} (p : G.Walk a b)
    (covers : ∀ v, v ∈ p.support)
    (fits : p.length + 1 ≤ walkCapacity 4 ⌈Real.sqrt ((Fintype.card V : ℝ) * 4)⌉₊) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)⌉₊ := by
  rw [delay]
  classical
  refine legal_calendar_of_coveringWalk p.getVert ?_ ?_ ?_ fits
  · intro i
    by_cases hi : i < p.length
    · exact Or.inr (p.adj_getVert_succ hi)
    · exact Or.inl ((p.getVert_of_length_le (i := i) (by omega)).trans
        (p.getVert_of_length_le (i := i + 1) (by omega)).symm)
  · intro v
    rw [← delay]
    exact Finset.le_sup (f := w) (Finset.mem_univ v)
  · intro v
    refine ⟨p.support.idxOf v, ?_, p.getVert_support_idxOf (covers v)⟩
    simpa only [SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr (covers v)

theorem delayFour_of_hamiltonian_walk {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delay : maximumDelay w = 4) {a b : V} (p : G.Walk a b)
    (covers : ∀ v, v ∈ p.support) (short : p.length + 1 ≤ Fintype.card V) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)⌉₊ := by
  apply delayFour_of_walk_capacity delay p covers
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 4)⌉₊
  have ceilBound : Real.sqrt ((Fintype.card V : ℝ) * 4) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (Fintype.card V : ℝ) * 4 by positivity)
  have enough : Fintype.card V * 4 ≤ k^2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) * 4 ≤ (k : ℝ)^2 by
      nlinarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * 4)])
  change p.length + 1 ≤ walkCapacity 4 k
  have bound := enough.trans (sq_le_weighted_walkCapacity (by decide : 0 < 4) k)
  exact short.trans (by omega)

theorem delayFour_of_odd_square_and_one_repeat {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delay : maximumDelay w = 4) {a b : V} (p : G.Walk a b)
    (covers : ∀ v, v ∈ p.support) (q : ℕ) (order : Fintype.card V = (2 * q + 1)^2)
    (short : p.length + 1 ≤ Fintype.card V + 1) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)⌉₊ := by
  apply delayFour_of_walk_capacity delay p covers
  have deadline : ⌈Real.sqrt ((Fintype.card V : ℝ) * 4)⌉₊ = 2 * (2 * q + 1) := by
    have radicand : (Fintype.card V : ℝ) * 4 = ((2 * (2 * q + 1) : ℕ) : ℝ)^2 := by
      rw [order]
      push_cast
      ring
    rw [radicand, Real.sqrt_sq (by positivity), Nat.ceil_natCast]
  rw [deadline]
  have h := walkCapacity_identity (by decide : 0 < 4) (2 * (2 * q + 1))
  have remainder : 2 * (2 * q + 1) % 4 = 2 := by omega
  rw [remainder] at h
  have cap : walkCapacity 4 (2 * (2 * q + 1)) = Fintype.card V + 1 := by
    rw [order]
    nlinarith
  rw [cap]
  exact short

end YuWeightedBurning

#print axioms YuWeightedBurning.delayFour_of_walk_capacity
#print axioms YuWeightedBurning.delayFour_of_hamiltonian_walk
#print axioms YuWeightedBurning.delayFour_of_odd_square_and_one_repeat
