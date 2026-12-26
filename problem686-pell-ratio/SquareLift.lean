/- Derived from Rep3 in Erdos686K3.lean. Shift the middle term from y to 2y²−1. -/
namespace SquareLift686
def Rep3 (N m n : Nat) : Prop :=
  (m+1)*(m+2)*(m+3) = N*((n+1)*(n+2)*(n+3)) ∧ 1 ≤ n ∧ n+3 ≤ m

theorem lift (n m t : Nat) (hn : 1 ≤ n) (hm : m+3 = 2*(n+2)^2)
    (ht : t*t = 4*(n+2)*(m+2)) : Rep3 (t*t) m n := by
  have h : m+1 = 2*(n+1)*(n+3) := by grind
  exact ⟨by rw [ht, h, hm]; grind, hn, by grind⟩

theorem quartic (u v : Nat) (hu : 2 ≤ u) (h : v*v+1 = 2*(u*u)^2) :
    Rep3 ((2*u*v)^2) (v*v-2) (u*u-2) := by
  have hu' := Nat.mul_le_mul hu hu
  have hh := Nat.mul_le_mul hu' hu'
  rw [Nat.pow_two (u*u)] at h
  have hv : 4 ≤ v*v := by omega
  have eu : u*u-2+2 = u*u := by omega
  have ev : v*v-2+2 = v*v := by omega
  rw [Nat.pow_two]
  apply lift
  · omega
  · rw [Nat.add_succ, ev, eu]
    rw [Nat.pow_two]; exact h
  · rw [ev, eu]
    grind

theorem new_edge : Rep3 (6214^2) 57119 167 := quartic 13 239 (by decide) (by decide)
#print axioms new_edge
end SquareLift686
