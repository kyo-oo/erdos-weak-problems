/- Local dependency: compile problem389-consecutive-product/Ratio.lean
and put its .olean directory on LEAN_PATH. The variable n denotes
the first integer in the block (one above the index in Erdos677). -/
import Ratio

namespace Separation677
open Ratio389

def fac : Nat → Nat
  | 0 => 1
  | k+1 => fac k*(k+1)
def Window (n k L : Nat) :=
  (∀ i, i < k → n+i ∣ L) ∧ (∀ m, (∀ i, i < k → n+i ∣ m) → L ∣ m)

private theorem peel (n k : Nat) : prodRange n (k+1) = n * prodRange (n+1) k := by
  induction k with
  | zero => simp [prodRange]
  | succ k ih =>
    rw [prodRange,ih,prodRange]
    grind

private theorem scale (n k L : Nat) (h : ∀ i, i < k+1 → n+i ∣ L) :
    prodRange n (k+1) ∣ fac k*L := by
  induction k generalizing n with
  | zero => simpa [prodRange,fac] using h 0 (by omega)
  | succ k ih =>
    have hl := ih n (fun i hi => h i (by omega))
    have hr := ih (n+1) (by intro i hi; rw [Nat.add_assoc]; exact h _ (by omega))
    have h1 : prodRange n (k+2) ∣ (n+(k+1))*(fac k*L) := by
      rw [prodRange]; exact Nat.mul_dvd_mul_left _ hl
    have h2 : prodRange n (k+2) ∣ n*(fac k*L) := by
      rw [peel]; exact Nat.mul_dvd_mul_left _ hr
    rw [Nat.add_mul] at h1
    rw [fac,show fac k*(k+1)*L=(k+1)*(fac k*L) by grind]
    exact (Nat.dvd_add_iff_right h2).mpr h1

private theorem divides (n k i : Nat) (h : i < k) : n+i ∣ prodRange n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prodRange]
    by_cases e : i=k
    · subst i; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

private theorem extract {n k L : Nat} (hn : 0 < n) (h : Window n (k+1) L) :
    ∃ a, prodRange n (k+1)=L*a ∧ 0<a ∧ a ∣ fac k := by
  obtain ⟨a,ha⟩ := h.2 _ (divides n (k+1))
  have hp := pos hn (k+1)
  rw [ha] at hp
  have hL : 0 < L := Nat.pos_of_mul_pos_right hp
  have hd := scale n k L h.1
  rw [ha,Nat.mul_comm _ L] at hd
  exact ⟨a,ha,Nat.pos_of_mul_pos_left hp,Nat.dvd_of_mul_dvd_mul_left hL hd⟩

private theorem separation {a b F : Nat} (h : a<b) (hp : 0<F)
    (da : a ∣ F) (db : b ∣ F) :
    (a+b)^2 ≤ (4*F+1)*(b-a)^2 := by
  obtain ⟨u,hu⟩ := da
  obtain ⟨v,hv⟩ := db
  have hvp : 0 < v := by
    by_cases he : v=0
    · simp [he] at hv; omega
    · omega
  have hh : v < u := by
    have := Nat.mul_lt_mul_of_pos_right h hvp
    exact Nat.lt_of_mul_lt_mul_left (show a*v < a*u by omega)
  let g := b-a
  have hg : a+g=b := by unfold g; omega
  have h1 := Nat.mul_le_mul_left (a*b) (show v+1 ≤ u by omega)
  have h2 : a*b ≤ F*g := by
    rw [show a*b*(v+1)=a*F+a*b by grind,show a*b*u=a*F+F*g by grind] at h1
    omega
  have hg1 : 1 ≤ g := by omega
  have e := Nat.mul_le_mul h2 hg1
  rw [Nat.mul_one, Nat.mul_assoc,← Nat.pow_two] at e
  change (a+b)^2 ≤ (4*F+1)*g^2
  rw [show (a+b)^2=4*(a*b)+g^2 by grind,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

set_option maxHeartbeats 1500000 in
theorem gap_bound {n d k L : Nat} (hn : 0<n) (hd : 0<d)
    (h : Window n (k+1) L) (h' : Window (n+d) (k+1) L) :
    (2*n+d)^2 ≤ ((k+1)*d)^2 * (4*fac k+1) := by
  obtain ⟨a,ea,ha,da⟩ := extract hn h
  obtain ⟨b,eb,hb,db⟩ := extract (by omega : 0<n+d) h'
  have lt := strict hn hd (show 0<k+1 by omega)
  rw [ea,eb] at lt
  have hab := Nat.lt_of_mul_lt_mul_left lt
  have hfac : ∀ j, 0 < fac j := by
    intro j
    induction j with
    | zero => exact Nat.zero_lt_one
    | succ k ih => rw [fac]; exact Nat.mul_pos ih (by omega)
  have hs := separation hab (hfac k) da db
  have hl := pos hn (k+1)
  rw [ea] at hl
  have hr := ratio n d (k+1) hn
  rw [ea,eb] at hr
  let A := 2*n+d
  let D := (k+1)*d
  have u : A*(b-a) ≤ D*(a+b) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<L from Nat.pos_of_mul_pos_right hl)
    have e : A*(L*b) ≤ D*(L*b)+(A+D)*(L*a) := hr
    rw [show D*(L*b)+(A+D)*(L*a)=A*(L*a)+L*(D*(a+b)) by grind] at e
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib, Nat.mul_left_comm L A b, Nat.mul_left_comm L A a]
    omega
  have t : A*(b-a)*(A*(b-a)) ≤ D^2*((4*fac k+1)*(b-a)^2) := Nat.le_trans (Nat.mul_le_mul u u) (by
    rw [show D*(a+b)*(D*(a+b))=D^2*((a+b)^2) by grind]
    exact Nat.mul_le_mul_left (D^2) hs)
  rw [show A*(b-a)*(A*(b-a))=A^2*(b-a)^2 by grind,← Nat.mul_assoc] at t
  exact Nat.le_of_mul_le_mul_right t (Nat.pow_pos (by omega))

#print axioms gap_bound
end Separation677
