/- A bound for the one-term left interval. Sum equality is encoded
with an arbitrary positive scale L and weights w i = n*L/(c+i). -/
namespace Variance288

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total f j + f j
def v (r i : Nat) := if 2*i ≤ r then (r-2*i)^2 else (2*i-r)^2

private theorem square (r i : Nat) : v r i + 4*r*i = r^2+4*i^2 := by
  unfold v
  split
  · have h : r-2*i+2*i=r := by omega
    grind
  · have h : 2*i-r+r=2*i := by omega
    grind

private theorem moment (r j : Nat) :
    3*total (v r) j + 6*r*j^2+6*j^2 = 3*r^2*j+4*j^3+2*j+6*r*j := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [total]
    have := square r j
    grind

private theorem weighted (r c M : Nat) (w : Nat → Nat) (j : Nat)
    (h : ∀ i, i < j → (c+i)*w i=M) :
    total (fun i => v r i*w i) j + 4*(2*c+r)*M*j + 2*M*j =
    (2*c+r)^2*total w j + 4*c*M*j + 2*M*j^2 := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h j (by omega)
    have hs := square r j
    have step : v r j*w j + 4*(2*c+r)*M = (2*c+r)^2*w j + 4*(c+j)*M := by
      rw [← h2]
      grind
    rw [total,total]
    grind

private theorem bounds (r c M : Nat) (w : Nat → Nat) (j : Nat)
    (h : ∀ i, i < j → (c+i)*w i=M) :
    c*total (fun i => v r i*w i) j ≤ total (v r) j*M := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [total,total,Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add (ih (fun i hi => h i (by omega)))
    have he := h j (by omega)
    rw [Nat.mul_left_comm, ← he]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

private theorem first (f : Nat → Nat) (j : Nat) : f 0 ≤ total f (j+1) := by
  induction j with
  | zero => simp [total]
  | succ j ih => rw [total]; omega

set_option maxHeartbeats 1500000 in
theorem singleton (n c k L : Nat) (w : Nat → Nat)
    (hn : 0 < n) (hc : 0 < c) (hk : 2 ≤ k) (hl : 0 < L)
    (h : ∀ i, i < k → (c+i)*w i=n*L) (hs : total w k=L) :
    2*n*k < 2*c+k-1 ∧ 6*c < k^2 := by
  let r := k-1
  let D := 2*c+r
  let V := total (fun i => v r i*w i) k
  have hr : k=r+1 := by unfold r; omega
  have hd : D=2*c+r := rfl
  have hd0 : 0 < D := by omega
  have hV : 0 < V := by
    have h0 := h 0 (by omega)
    have hw : 0 < w 0 := by
      have := Nat.mul_pos hn hl
      by_cases e : w 0 = 0
      · simp [e] at h0; omega
      · omega
    have hp : 0 < v r 0 := by simp [v]; exact Nat.pow_pos (by omega)
    unfold V
    rw [hr]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hp hw) (first (fun i => v r i*w i) r)
  have hw := weighted r c (n*L) w k h
  rw [hs] at hw
  have he : V+(2*n*k)*(D*L)=D*(D*L) := by
    unfold V D
    grind
  have hlt := Nat.lt_of_mul_lt_mul_right (show 2*n*k*(D*L)<D*(D*L) by omega)
  refine ⟨by omega, ?_⟩
  have he1 := Nat.mul_le_mul_right (D*L) (show 2*n*k+1 ≤ D by omega)
  rw [Nat.add_mul, Nat.one_mul] at he1
  have hv : D*L ≤ V := by omega
  have hle : 2*k*(n*L) ≤ V := by
    rw [show 2*k*(n*L)=2*n*k*L by grind]
    exact Nat.le_trans (Nat.mul_le_mul_right L (Nat.le_of_lt hlt)) hv
  have hu := bounds r c (n*L) w k h
  have hfinal : 6*c*(k*(n*L)) ≤ (3*total (v r) k)*(n*L) := by
    rw [show 6*c*(k*(n*L))=3*(c*(2*k*(n*L))) by grind, Nat.mul_assoc 3]
    exact Nat.mul_le_mul_left 3 (Nat.le_trans (Nat.mul_le_mul_left c hle) hu)
  have e : 3*total (v r) k+k=k^3 := by have := moment r k; grind
  have ee : 3*total (v r) k < k^2*k := by rw [show k^2*k=k^3 by grind]; omega
  rw [← Nat.mul_assoc] at hfinal
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
    (Nat.le_of_mul_le_mul_right hfinal (Nat.mul_pos hn hl)) ee)

#print axioms singleton

private theorem unique {c k M : Nat} {w : Nat → Nat}
    (hm : M%2=0) (h : ∀ i, i < k → (c+i)*w i=M)
    (i j : Nat) (hj : j < k) (hlt : i < j)
    (hi : w i%2=1) (hj' : w j%2=1) : False := by
  have e (a : Nat) (ha : a < k) (hw : w a%2=1) : (c+a)%2=0 := by
    have hh := congrArg (· % 2) (h a ha)
    simp only [Nat.mul_mod (c+a),hw,Nat.mul_one,Nat.mod_mod,hm] at hh
    exact hh
  have el := e i (by omega) hi
  have er := e j hj hj'
  let t := (i+j)/2
  have ht : i < t ∧ t < j ∧ t+t=i+j := by unfold t; omega
  have ht' : t < k := by omega
  have ee : w t*(w i+w j) = 2*(w i*w j) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < c+t by omega)
    have h1 := h i (by omega)
    have h2 := h j hj
    have h3 := h t ht'
    have h4 := ht.2.2
    grind
  have hw : w t%2=1 := by
    by_cases he : 2 ∣ w t
    · obtain ⟨a,ha⟩ := he
      obtain ⟨b,hb⟩ := show 2 ∣ w i+w j by omega
      rw [ha,hb,Nat.mul_assoc] at ee
      have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ee
      have hh : 2 ∣ w i*w j := by rw [← heq]; exact Nat.dvd_trans (Nat.dvd_mul_right 2 b) (Nat.dvd_mul_left _ _)
      have hx := Nat.mod_eq_zero_of_dvd hh
      rw [Nat.mul_mod,hi,hj'] at hx
      contradiction
    · omega
  exact unique hm h i t ht' ht.1 hi hw
termination_by j

private theorem parity (w : Nat → Nat) (k : Nat)
    (hu : ∀ i j, j < k → i < j → w i%2=1 → w j%2=1 → False) :
    total w k%2 = 0 ↔ ∀ i, i < k → w i%2=0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have hi := ih (fun i j hj => hu i j (by omega))
    rw [total]
    by_cases e : w k%2=1
    · have h0 : total w k%2=0 := hi.mpr (fun i hi => by
        have hne : w i%2 ≠ 1 := fun hw => hu i k (by omega) hi hw e
        omega)
      constructor
      · intro h; omega
      · intro h; have := h k (by omega); omega
    · constructor
      · intro h i hi'
        by_cases e' : i = k
        · subst i; omega
        · exact hi.mp (by omega) i (by omega)
      · intro h; have := hi.mpr (fun i hi => h i (by omega)); omega

private theorem half (w : Nat → Nat) (k : Nat) (h : ∀ i, i < k → w i%2=0) :
    total (fun i => w i/2) k = total w k/2 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,total,ih (fun i hi => h i (by omega))]
    have := h k (by omega)
    omega

private theorem lower (n c k L : Nat) (w : Nat → Nat)
    (hn : 0 < n) (hc : 0 < c) (hk : 2 ≤ k) (hl : 0 < L)
    (h : ∀ i, i < k → (c+i)*w i=n*L) (hs : total w k=L) : k < 2*n := by
  by_cases hL : L%2=0
  · have hm : n*L%2=0 := by rw [Nat.mul_mod,hL]; simp
    have hw := (parity w k (unique hm h)).mp (by omega)
    refine lower n c k (L/2) (fun i => w i/2) hn hc hk (by omega) ?_ ?_
    · intro i hi
      rw [← Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero (hw i hi)), h i hi,
        Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero hL)]
    · rw [half w k hw,hs]
  · have hc2 : Nat.Coprime 2 L := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show L%2=1 by omega]
      decide
    have ex : ∃ a, 2^a ≤ k ∧ k < 2^(a+1) := by
      have aux (j : Nat) (hj : k < 2^j) : ∃ a, 2^a ≤ k ∧ k < 2^(a+1) := by
        induction j with
        | zero => simp at hj; omega
        | succ j ih =>
          by_cases hh : k < 2^j
          · exact ih hh
          · exact ⟨j,by omega,hj⟩
      exact aux k Nat.lt_two_pow_self
    obtain ⟨a,ha,hb⟩ := ex
    let d := 2^a
    let i := d-1-(c-1)%d
    have hp : 0 < d := Nat.two_pow_pos _
    have hm := Nat.mod_lt (c-1) hp
    have hi : i < k := by unfold i d at *; omega
    have hd : d ∣ c+i := by
      refine ⟨(c-1)/d+1,?_⟩
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.div_add_mod (c-1) d
      unfold i
      omega
    have hd' : d ∣ n*L := by rw [← h i hi]; exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
    have := Nat.le_of_dvd hn ((hc2.pow_left a).dvd_of_dvd_mul_right hd')
    rw [Nat.pow_succ] at hb
    omega
termination_by L

theorem no_singleton (n c k L : Nat) (w : Nat → Nat)
    (hn : 0 < n) (hc : 0 < c) (hk : 2 ≤ k) (hl : 0 < L)
    (h : ∀ i, i < k → (c+i)*w i=n*L) (hs : total w k=L) : False := by
  obtain ⟨ha,hb⟩ := singleton n c k L w hn hc hk hl h hs
  have ht := lower n c k L w hn hc hk hl h hs
  have he := Nat.mul_le_mul_right k (show k+1 ≤ 2*n by omega)
  rw [Nat.add_mul,Nat.one_mul] at he
  rw [Nat.pow_two] at hb
  omega

#print axioms no_singleton
end Variance288
