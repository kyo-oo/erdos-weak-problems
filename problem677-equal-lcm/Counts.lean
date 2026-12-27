import Layers
import Separation
namespace Layers
open Ratio389 Separation677
set_option maxHeartbeats 1800000

theorem floor_count {q : Nat} (hq : 1<q) (n k : Nat) :
    hits q (n+1) k+n/q=(n+k)/q := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    have hl : 0<q := by omega
    have step (x : Nat) : (x+1)/q=x/q+(if q ∣ x+1 then 1 else 0) := by
      rw [Nat.add_div hl,Nat.div_eq_of_lt hq,Nat.mod_eq_of_lt hq,Nat.add_zero]
      have g := Nat.mod_lt x hl
      have e : q ∣ x+1 ↔ q≤x%q+1 := by
        have hh := Nat.div_add_mod x q
        have dd := Nat.dvd_mul_right q (x/q)
        have f : x+1=q*(x/q)+(x%q+1) := by omega
        rw [f,← Nat.dvd_add_iff_right dd]
        exact ⟨Nat.le_of_dvd (by omega),fun h => by rw [show x%q+1=q by omega]; exact Nat.dvd_refl _⟩
      by_cases h : q ∣ x+1
      · rw [if_pos h,if_pos (e.mp h)]
      · rw [if_neg h,if_neg (fun d => h (e.mpr d))]
    rw [hits,show n+1+k=n+k+1 by omega,← Nat.add_assoc n k,step]
    omega

theorem formula {q : Nat} (hq : 1<q) (n k : Nat) :
    hits q (n+1) k=k/q+(if q≤n%q+k%q then 1 else 0) := by
  have d := floor_count hq n k
  rw [Nat.add_div (by omega : 0<q)] at d
  omega

theorem stable {q n k d : Nat} (hq : 1<q) (hn : 0<n) (h : q ∣ d ∨ q ∣ k) :
    hits q n k=hits q (n+d) k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [show a.succ+d=a+d+1 by omega,formula hq,formula hq]
  rcases h with ⟨z,rfl⟩|hk
  · rw [Nat.add_mul_mod_self_left]
  · rw [Nat.mod_eq_zero_of_dvd hk,Nat.add_zero,Nat.add_zero,
        if_neg (Nat.not_le.mpr (Nat.mod_lt _ (by omega))),
        if_neg (Nat.not_le.mpr (Nat.mod_lt _ (by omega)))]

theorem diff {q n m : Nat} (hq : 1<q) (hn : 0<n) (hm : 0<m) (k : Nat) :
    hits q n k≤hits q m k+1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [formula hq,formula hq]; split <;> split <;> omega

theorem occurs (q n k : Nat) : 0<hits q n k ↔ ∃ i, i<k ∧ q ∣ n+i := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [hits]
    by_cases e : q ∣ n+k
    · rw [if_pos e]; exact ⟨fun _ => ⟨k,by omega,e⟩, by intro;omega⟩
    · rw [if_neg e,Nat.add_zero,ih]
      constructor
      · rintro ⟨i,hi,d⟩; exact ⟨i,by omega,d⟩
      · rintro ⟨i,hi,d⟩
        exact ⟨i,by by_cases g : i=k; subst i; contradiction; omega,d⟩

theorem high {p j : Nat} (hp : Prime p) (hj : 0<j) : 1<p^j := by
  have := Nat.pow_le_pow_right (show 0<p by have := hp.1;omega) hj
  rw [Nat.pow_one] at this
  have := hp.1;omega

theorem reaches {p n k L j : Nat} (hp : Prime p) (hj : 0<j) (hl : 0<L)
    (h : Window n k L) : 0<hits (p^j) n k ↔ p^j ∣ L := by
  rw [occurs]
  constructor
  · rintro ⟨i,hi,d⟩; exact Nat.dvd_trans d (h.1 i hi)
  intro d
  apply Classical.byContradiction
  intro no
  have pp := hp.1
  have pd : p ∣ L := Nat.dvd_trans (by have g := Nat.pow_dvd_pow p hj; rw [Nat.pow_one] at g;exact g) d
  have dv : L ∣ L/p := by
    apply h.2
    intro i hi
    obtain ⟨u,hu⟩ := h.1 i hi
    have du : p ∣ u := by
      apply Classical.byContradiction
      intro e
      rw [hu] at d
      exact no ⟨i,hi,((cop hp e).pow_left j).dvd_of_dvd_mul_right d⟩
    rw [hu,Nat.mul_div_assoc _ du]
    exact Nat.dvd_mul_right _ _
  have e := Nat.mul_div_cancel' pd
  have hh : 0<L/p := Nat.pos_of_mul_pos_left (show 0<p*(L/p) by rw [e]; exact hl)
  have := Nat.le_of_dvd hh dv
  have := Nat.mul_le_mul_right (L/p) pp
  omega

theorem long_power {p j n m k L : Nat} (hp : Prime p) (hj : 0<j) (hl : 0<L)
    (hn : 0<n) (hm : 0<m) (hk : k≤p^j) (a : Window n k L) (b : Window m k L) :
    hits (p^j) n k=hits (p^j) m k := by
  have bound (x : Nat) (hx : 0<x) : hits (p^j) x k≤1 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
    have h0 := high hp hj
    rw [formula h0]
    by_cases e : k=p^j
    · rw [e,Nat.div_self (by omega),Nat.mod_self,Nat.add_zero,if_neg (Nat.not_le.mpr (Nat.mod_lt _ (by omega)))]; omega
    rw [Nat.div_eq_of_lt (by omega : k<p^j)]
    split <;> omega
  have := bound n hn
  have := bound m hm
  have := (reaches hp hj hl a).trans (reaches hp hj hl b).symm
  omega

#print axioms formula
#print axioms long_power
end Layers
