import WalkCalendar

namespace YuWeightedBurning

private theorem width_fits_some_interval {W k m : ℕ} (positive : 0 < W)
    (enough : 2 * m ≤ W + 2) (sizes : Fin m → ℕ)
    (total : ∑ side, sizes side = walkCapacity W (k + 1)) :
    ∃ side, 2 * (k / W) + 1 ≤ sizes side := by
  let q := k / W
  by_contra! small
  have bound : ∑ side, sizes side ≤ m * (2 * q) := by
    calc
      _ ≤ ∑ _ : Fin m, 2 * q := Finset.sum_le_sum (fun i _ => by
        have h := small i
        change sizes i < 2 * q + 1 at h
        omega)
      _ = _ := by simp
  have oldCap : W * q ^ 2 ≤ walkCapacity W k := by
    have mulLe : W * q ≤ k := by
      dsimp [q]
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self k W
    have square := (Nat.pow_le_pow_left mulLe 2).trans (sq_le_weighted_walkCapacity positive k)
    apply Nat.le_of_mul_le_mul_left _ positive
    exact (show W * (W * q ^ 2) = (W * q) ^ 2 by ring).le.trans square
  have factor : 2 * m * q ≤ W * q ^ 2 + 2 * q := by
    by_cases zero : q = 0
    · simp [zero]
    have big : W ≤ W * q := by
      calc
        W = W * 1 := by simp
        _ ≤ W * q := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr zero)
    nlinarith only [Nat.mul_le_mul_right q (enough.trans (Nat.add_le_add_right big 2))]
  rw [total, walkCapacity_succ] at bound
  change walkCapacity W k + (2 * q + 1) ≤ m * (2 * q) at bound
  rw [show m * (2 * q) = 2 * m * q by ring] at bound
  omega

private theorem centers_for_path_sizes {W m : ℕ} (positive : 0 < W)
    (enough : 2 * m ≤ W + 2) (count : 0 < m) (k : ℕ) (sizes : Fin m → ℕ)
    (total : ∑ side, sizes side = walkCapacity W k) :
    ∃ center : ℕ → Fin m × ℕ, ∀ side i, i < sizes side →
      ∃ j < k, (center j).1 = side ∧
        i ≤ (center j).2 + j / W ∧ (center j).2 ≤ i + j / W := by
  induction k generalizing sizes with
  | zero =>
    simp only [walkCapacity, Finset.range_zero, Finset.sum_empty] at total
    have empty (side : Fin m) : sizes side = 0 :=
      Nat.eq_zero_of_le_zero (total ▸ Finset.single_le_sum
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ side))
    refine ⟨fun _ => (⟨0, count⟩, 0), fun side i hi => ?_⟩
    rw [empty side] at hi
    omega
  | succ k ih =>
    classical
    obtain ⟨side, enoughHere⟩ := width_fits_some_interval positive enough sizes total
    let width := 2 * (k / W) + 1
    let shortened := Function.update sizes side (sizes side - width)
    have point : ∀ j, sizes j = shortened j + if j = side then width else 0 := by
      intro j
      by_cases same : j = side
      · subst j
        have enoughWidth : width ≤ sizes side := enoughHere
        simpa [shortened] using (Nat.sub_add_cancel enoughWidth).symm
      · simp [shortened, same]
    have shortTotal : ∑ j, shortened j = walkCapacity W k := by
      have summed : ∑ j, sizes j = (∑ j, shortened j) + width := by
        conv_lhs => rw [show sizes = fun j => shortened j + if j = side then width else 0
          from funext point]
        simp [Finset.sum_add_distrib]
      rw [walkCapacity_succ] at total
      change (∑ j, sizes j) = walkCapacity W k + width at total
      omega
    obtain ⟨prior, covers⟩ := ih shortened shortTotal
    let center (j : ℕ) := if j = k then (side, shortened side + k / W) else prior j
    refine ⟨center, fun part i hi => ?_⟩
    by_cases old : i < shortened part
    · obtain ⟨j, hj, hside, low, high⟩ := covers part i old
      exact ⟨j, by omega, by simpa [center, Nat.ne_of_lt hj] using ⟨hside, low, high⟩⟩
    · have equal : part = side := by
        by_contra ne
        exact old (by simpa [shortened, ne] using hi)
      subst part
      have sizesEq : sizes side = shortened side + width := by simpa using point side
      rw [sizesEq] at hi
      refine ⟨k, by omega, ?_⟩
      simp only [center, ite_true, true_and]
      dsimp [width] at hi
      omega

/-- A cover by m separately indexed walks can use the full capacity when
the delay bound is at least twice m minus two. -/
theorem legal_calendar_of_walk_family {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {W m k : ℕ} (positive : 0 < W) (count : 0 < m) (enough : 2 * m ≤ W + 2)
    (walk : Fin m → ℕ → V)
    (steps : ∀ side i, walk side i = walk side (i + 1) ∨ G.Adj (walk side i) (walk side (i + 1)))
    (delays : ∀ v, w v ≤ W) (sizes : Fin m → ℕ)
    (covers : ∀ v, ∃ side i, i < sizes side ∧ walk side i = v)
    (budget : ∑ side, sizes side ≤ walkCapacity W k) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  classical
  let first : Fin m := ⟨0, count⟩
  let slack := walkCapacity W k - ∑ side, sizes side
  let padded (side : Fin m) := sizes side + if side = first then slack else 0
  have total : ∑ side, padded side = walkCapacity W k := by
    simpa [padded, Finset.sum_add_distrib, slack] using Nat.add_sub_of_le budget
  obtain ⟨center, covered⟩ := centers_for_path_sizes positive enough count k padded total
  let S : Calendar V := fun t =>
    let pt := center (k - 1 - t)
    if t < k then some (walk pt.1 pt.2) else none
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨side, i, hi, rfl⟩ := covers v
  have extended : i < padded side := hi.trans_le (Nat.le_add_right ..)
  obtain ⟨j, hj, sameSide, lower, upper⟩ := covered side i extended
  refine reach_of_center (steps side) delays hj ?_ lower upper
  have flip : k - 1 - (k - 1 - j) = j := by omega
  have inTime : k - 1 - j < k := by omega
  simp [S, flip, inTime, sameSide]

/-- A cover by disjoint paths gives the square-root deadline when the delay
bound is at least twice the number of paths minus two. -/
theorem ceiling_of_disjoint_path_family {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} {W m : ℕ} (positive : 0 < W) (count : 0 < m) (enough : 2 * m ≤ W + 2)
    (delays : ∀ v, w v ≤ W) {a b : Fin m → V} (path : ∀ side, G.Walk (a side) (b side))
    (simple : ∀ side, (path side).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ side, v ∈ (path side).support) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * W)⌉₊ := by
  classical
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * W)⌉₊
  let supports (i : Fin m) := (path i).support.toFinset
  have pairwise : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint supports := by
    intro i _ j _ ne
    simpa [supports, Finset.disjoint_left] using disjoint i j ne
  have lengths : ∑ i, ((path i).length + 1) ≤ Fintype.card V := by
    have total := Finset.card_le_univ (Finset.univ.biUnion supports)
    rw [Finset.card_biUnion pairwise] at total
    simpa [supports, List.toFinset_card_of_nodup (simple _).support_nodup] using total
  have sqrtLe : Real.sqrt ((Fintype.card V : ℝ) * W) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (Fintype.card V : ℝ) * W by positivity)
  have nLe : Fintype.card V * W ≤ k ^ 2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) * W ≤ (k : ℝ) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * W)])
  have cardLe : Fintype.card V ≤ walkCapacity W k := by
    have weighted := nLe.trans (sq_le_weighted_walkCapacity positive k)
    rw [Nat.mul_comm W (walkCapacity W k)] at weighted
    exact Nat.le_of_mul_le_mul_right weighted positive
  change ∃ S : Calendar V, Legal G w S ∧ Completes G w S k
  refine legal_calendar_of_walk_family positive count enough (fun side => (path side).getVert)
    ?_ delays (fun side => (path side).length + 1) ?_ (lengths.trans cardLe)
  · intro side i
    by_cases hi : i < (path side).length
    · exact Or.inr ((path side).adj_getVert_succ hi)
    · exact Or.inl (((path side).getVert_of_length_le (i := i) (by omega)).trans
        ((path side).getVert_of_length_le (i := i + 1) (by omega)).symm)
  · intro v
    obtain ⟨side, present⟩ := covers v
    refine ⟨side, (path side).support.idxOf v, ?_, (path side).getVert_support_idxOf present⟩
    simpa only [SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr present

theorem delay_four_of_three_disjoint_paths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delay : maximumDelay w = 4)
    {a b : Fin 3 → V} (path : ∀ side, G.Walk (a side) (b side))
    (simple : ∀ side, (path side).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ side, v ∈ (path side).support) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)⌉₊ := by
  rw [delay]
  apply ceiling_of_disjoint_path_family (by decide : 0 < 4) (by decide) (by decide) _ path simple disjoint covers
  intro v
  rw [← delay]
  exact Finset.le_sup (f := w) (Finset.mem_univ v)


end YuWeightedBurning

#print axioms YuWeightedBurning.legal_calendar_of_walk_family
#print axioms YuWeightedBurning.ceiling_of_disjoint_path_family
#print axioms YuWeightedBurning.delay_four_of_three_disjoint_paths
