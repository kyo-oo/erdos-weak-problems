import Collision
namespace Collision461
private theorem checkPrime (p : Nat) (hp : 2 ≤ p)
    (h : ∀ d < p+1, d ∣ p → d=1 ∨ d=p) : Prime p :=
  ⟨hp, fun d hd => h d (by have := Nat.le_of_dvd (by omega) hd; omega) hd⟩

theorem thirteen (N : Nat) : Period 13 N ↔ 138600 ∣ N := by
  rw [period_iff (by decide)]
  constructor
  · intro h
    have a : 8 ∣ N := h 4 (by decide) (by decide) 2 (checkPrime 2 (by decide) (by decide)) (by decide)
    have b : 9 ∣ N := h 3 (by decide) (by decide) 3 (checkPrime 3 (by decide) (by decide)) (by decide)
    have c : 25 ∣ N := h 5 (by decide) (by decide) 5 (checkPrime 5 (by decide) (by decide)) (by decide)
    have d : 7 ∣ N := h 1 (by decide) (by decide) 7 (checkPrime 7 (by decide) (by decide)) (by decide)
    have e : 11 ∣ N := h 1 (by decide) (by decide) 11 (checkPrime 11 (by decide) (by decide)) (by decide)
    exact Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd a b) c) d) e
  · intro hn s hs hst p hp hl
    have h := hp.1
    have primes : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 := by
      have h1 : p ≠ 4 := by intro e; subst p; have := hp.2 2 (by decide); omega
      have h2 : p ≠ 6 := by intro e; subst p; have := hp.2 2 (by decide); omega
      have h3 : p ≠ 8 := by intro e; subst p; have := hp.2 2 (by decide); omega
      have h4 : p ≠ 9 := by intro e; subst p; have := hp.2 3 (by decide); omega
      have h5 : p ≠ 10 := by intro e; subst p; have := hp.2 2 (by decide); omega
      have h6 : p ≠ 12 := by intro e; subst p; have := hp.2 2 (by decide); omega
      omega
    have test : ∀ i < 6, ∀ q < 13, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=11 → (i+1)*q ∣ 138600 := by decide +kernel
    have hd := test (s-1) (by omega) p hl primes
    rw [Nat.sub_add_cancel hs] at hd
    exact Nat.dvd_trans hd hn
#print axioms thirteen
end Collision461
