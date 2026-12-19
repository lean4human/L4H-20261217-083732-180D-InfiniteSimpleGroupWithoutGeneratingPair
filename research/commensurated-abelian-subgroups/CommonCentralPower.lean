import Target
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.Subgroup.Simple

open scoped BigOperators

namespace KourovkaInfiniteSimple

theorem exists_central_pow_of_finitely_generated
    {G : Type*} [Group G] [Group.FG G] (x : G)
    (commutesWithPower : ∀ g : G, ∃ n : ℕ, 0 < n ∧ Commute g (x ^ n)) :
    ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Subgroup.center G := by
  classical
  obtain ⟨S, generates, finiteS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  choose exponent positive commutes using commutesWithPower
  let n := ∏ g ∈ finiteS.toFinset, exponent g
  refine ⟨n, Finset.prod_pos (fun g _ => positive g), ?_⟩
  have contains : Subgroup.closure S ≤ Subgroup.centralizer ({x ^ n} : Set G) := by
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨k, eq⟩ := Finset.dvd_prod_of_mem exponent (finiteS.mem_toFinset.mpr hg)
    change n = exponent g * k at eq
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [eq, pow_mul]
    exact ((commutes g).pow_right k).eq
  rw [generates] at contains
  exact Subgroup.mem_center_iff.mpr (fun g =>
    Subgroup.mem_centralizer_singleton_iff.mp (contains (Subgroup.mem_top g)))

theorem exists_no_commuting_positive_power
    {G : Type*} [Group G] [Group.FG G] [Infinite G] [IsSimpleGroup G]
    (x : G) (infiniteOrder : ¬ IsOfFinOrder x) :
    ∃ g : G, ∀ n : ℕ, 0 < n → ¬ Commute g (x ^ n) := by
  by_contra! h
  obtain ⟨n, positive, central⟩ := exists_central_pow_of_finitely_generated x h
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center G) with centerBot | centerTop
  · have eq : x ^ n = 1 := Subgroup.mem_bot.mp (centerBot ▸ central)
    exact infiniteOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, eq⟩)
  · have comm (a b : G) : a * b = b * a :=
      Subgroup.mem_center_iff.mp (centerTop.symm ▸ Subgroup.mem_top b) a
    let : CommGroup G := { ‹Group G› with mul_comm := comm }
    obtain ⟨p, prime, ⟨e⟩⟩ := exists_prime_addEquiv_ZMod (G := G)
    let : NeZero p := ⟨prime.ne_zero⟩
    have : Finite G := Finite.of_injective (fun g => e (Additive.ofMul g))
      (e.injective.comp Additive.ofMul.injective)
    exact not_finite G

end KourovkaInfiniteSimple

#print axioms KourovkaInfiniteSimple.exists_no_commuting_positive_power
