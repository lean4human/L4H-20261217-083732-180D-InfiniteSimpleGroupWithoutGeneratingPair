import Target
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group

namespace GeneratingPairs

open Subgroup

theorem solvable_of_triangle333 {G : Type*} [Group G] (x y : G)
    (x3 : x ^ 3 = 1) (y3 : y ^ 3 = 1) (xy3 : (x * y) ^ 3 = 1)
    (generates : closure ({x, y} : Set G) = ⊤) : Group.IsSolvable G := by
  let u := y * x⁻¹
  let v := x * u * x⁻¹
  let w := x * v * x⁻¹
  have uvw : u * v * w = 1 := by
    calc
      u * v * w = y ^ 3 * (x ^ 3)⁻¹ := by dsimp [u, v, w]; simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [y3, x3]; simp
  have vuw : v * u * w = 1 := by
    calc
      v * u * w = (x * y) ^ 3 * (x ^ 3)⁻¹ * (x ^ 3)⁻¹ := by
        have xinv2 : x⁻¹ * x⁻¹ = x := by
          apply mul_right_cancel (b := x * x)
          calc
            (x⁻¹ * x⁻¹) * (x * x) = 1 := by group
            _ = x * (x * x) := by simpa [pow_succ, mul_assoc] using x3.symm
        dsimp [u, v, w]
        calc
          x * (y * x⁻¹) * x⁻¹ * (y * x⁻¹) * (x * (x * (y * x⁻¹) * x⁻¹) * x⁻¹) =
            x * y * (x⁻¹ * x⁻¹) * y * x * y * (x ^ 3)⁻¹ := by
              simp only [pow_succ, pow_zero, one_mul]
              group
          _ = _ := by
            rw [xinv2, x3]
            simp only [pow_succ, pow_zero, one_mul, inv_one, mul_one]
            group
      _ = 1 := by rw [xy3, x3]; simp
  have commute : Commute u v := mul_right_cancel (uvw.trans vuw.symm)
  let N := closure ({u, v} : Set G)
  have uN : u ∈ N := subset_closure (Set.mem_insert _ _)
  have vN : v ∈ N := subset_closure (Set.mem_insert_of_mem _ rfl)
  have wEq : w = (u * v)⁻¹ := eq_inv_of_mul_eq_one_right uvw
  have wN : w ∈ N := wEq ▸ N.inv_mem (N.mul_mem uN vN)
  let e := MulAut.conj x
  have ev : e v = w := rfl
  have eu : e u = v := rfl
  have ew : e w = u := by
    calc
      e w = x ^ 3 * u * (x ^ 3)⁻¹ := by dsimp [e, w, v, MulAut.conj_apply]; simp only [pow_succ, pow_zero, one_mul]; group
      _ = u := by rw [x3]; simp
  have image : N.map e.toMonoidHom = N := by
    apply le_antisymm
    · rw [map_le_iff_le_comap]
      apply (closure_le _).mpr
      intro a ha
      rcases ha with h | h
      · rw [show a = u from h]
        change e u ∈ N
        rw [eu]
        exact vN
      · rw [show a = v from h]
        change e v ∈ N
        rw [ev]
        exact wN
    · apply (closure_le _).mpr
      intro a ha
      rcases ha with h | h
      · rw [show a = u from h]
        exact ⟨w, wN, ew⟩
      · rw [show a = v from h]
        exact ⟨u, uN, eu⟩
  have xNorm : x ∈ normalizer (N : Set G) := mem_normalizer_iff_map_conj_eq.mpr image
  have yEq : y = u * x := by dsimp [u]; group
  have yNorm : y ∈ normalizer (N : Set G) := by
    rw [yEq]
    exact (normalizer (N : Set G)).mul_mem (le_normalizer uN) xNorm
  have normTop : normalizer (N : Set G) = ⊤ := by
    apply top_unique
    rw [← generates]
    apply (closure_le _).mpr
    intro a ha
    rcases ha with h | h
    · exact (show a = x from h) ▸ xNorm
    · exact (show a = y from h) ▸ yNorm
  let : N.Normal := normalizer_eq_top_iff.mp normTop
  have : IsMulCommutative N := by
    apply isMulCommutative_closure
    intro a ha b hb diff
    rcases ha with h | h <;> rcases hb with k | k
    · exact (diff ((show a = u from h).trans (show b = u from k).symm)).elim
    · simpa only [show a = u from h, show b = v from k] using commute
    · simpa only [show a = v from h, show b = u from k] using commute.symm
    · exact (diff ((show a = v from h).trans (show b = v from k).symm)).elim
  let q := QuotientGroup.mk' N
  have qEqual : q y = q x := by
    have drops : q u = 1 := (QuotientGroup.eq_one_iff u).mpr uN
    rw [yEq, map_mul, drops, one_mul]
  have : IsCyclic (G ⧸ N) := by
    apply isCyclic_iff_exists_zpowers_eq_top.mpr
    refine ⟨q x, ?_⟩
    have all : (closure ({x, y} : Set G)).map q = ⊤ := by
      rw [generates, Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)]
    rwa [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton, qEqual,
      Set.pair_eq_singleton, ← zpowers_eq_closure] at all
  exact Group.isSolvable_of_subgroup_quotient N

/-- A pair satisfying the three order-divisibility conditions for the Euclidean
triangle group cannot generate an infinite simple group. -/
theorem not_generates_of_triangle333 {G : Type*} [Group G] [Infinite G]
    [IsSimpleGroup G] (x y : G) (x3 : x ^ 3 = 1) (y3 : y ^ 3 = 1)
    (xy3 : (x * y) ^ 3 = 1) :
    closure ({x, y} : Set G) ≠ ⊤ := by
  intro generates
  have commutes := IsSimpleGroup.comm_iff_isSolvable.mpr (solvable_of_triangle333 x y x3 y3 xy3 generates)
  let : CommGroup G := { ‹Group G› with mul_comm := commutes }
  let : Finite G := IsSimpleGroup.finite
  exact not_finite G

end GeneratingPairs

#print axioms GeneratingPairs.not_generates_of_triangle333
