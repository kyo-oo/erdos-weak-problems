import Locked

namespace Rays1212
open Strip1212

/-- No unbounded nearest-neighbour walk in a fixed rational strip, even
    if prime coordinates are allowed and the walk can visit points again. -/
theorem rational {a b : Nat} (ha : 0<a) (hb : 0<b) (hab : Nat.Coprime a b)
    (W : Nat) (x y : Nat → Nat)
    (hc : ∀ t, Nat.Coprime (x t) (y t))
    (he : ∀ t, Edge (x t) (y t) (x (t+1)) (y (t+1)))
    (hw : ∀ t, Near a b W (x t) (y t)) :
    ∃ s, ∀ t, x t+y t < s := by
  by_cases h : a+b=5 ∨ 7≤a+b
  · exact bounded hab h W x y hc he hw
  by_cases f : b=1
  · subst b
    by_cases g : a=1
    · subst a
      exact Strip1212.bounded W x y hc he (by simpa only [Near,Nat.one_mul] using hw)
    exact integer_slope (by omega) W x y hc he hw
  by_cases g : a=1
  · subst a
    have e : ∀ t, Edge (y t) (x t) (y (t+1)) (x (t+1)) := by
      intro t
      have := he t
      unfold Edge at *;omega
    obtain ⟨s,hs⟩ := integer_slope (a:=b) (by omega) W y x (fun t => (hc t).symm)
      e (fun t => ⟨(hw t).2,(hw t).1⟩)
    exact ⟨s,fun t => by simpa only [Nat.add_comm] using hs t⟩
  have cases' : (a=2 ∧ b=2) ∨ (a=2 ∧ b=4) ∨ (a=4 ∧ b=2) ∨ (a=3 ∧ b=3) := by omega
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact absurd hab (by decide)

theorem escapes {a b : Nat} (ha : 0<a) (hb : 0<b) (hab : Nat.Coprime a b)
    (x y : Nat → Nat)
    (hc : ∀ t, Nat.Coprime (x t) (y t))
    (he : ∀ t, Edge (x t) (y t) (x (t+1)) (y (t+1)))
    (hu : ∀ s, ∃ t, s≤x t+y t) (W T : Nat) :
    ∃ t, T≤t ∧ ¬ Near a b W (x t) (y t) := by
  apply Classical.byContradiction
  intro h
  have small (t : Nat) : Near a b W (x (T+t)) (y (T+t)) :=
    Classical.byContradiction (fun hn => h ⟨T+t,by omega,hn⟩)
  obtain ⟨s,hs⟩ := rational ha hb hab W (fun t => x (T+t)) (fun t => y (T+t))
    (fun t => hc _) (fun t => he (T+t)) small
  have lim (t : Nat) : x t+y t ≤ x 0+y 0+t := by
    induction t with
    | zero => omega
    | succ t ih => have e := he t; unfold Edge at e;omega
  obtain ⟨t,ht⟩ := hu (s+x 0+y 0+T)
  have := lim t
  have m := hs (t-T)
  rw [show T+(t-T)=t by omega] at m
  omega

#print axioms rational
#print axioms escapes
end Rays1212
