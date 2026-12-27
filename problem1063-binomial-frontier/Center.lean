import DistanceTest
/- Periods among the common multiples of the block entries 1,...,K.
A test at a single centered start detects the universal property. -/
namespace Deficit1063
open Ratio389 Exempt1063 Layers
set_option maxHeartbeats 2200000

def Good (a k j : Nat) := ∀ p, Prime p → Pass p a k j
def Common (K S : Nat) := ∀ i, 0<i → i≤K → i ∣ S
def Period (k j S : Nat) := ∀ a, 0<a → (Good a k j ↔ Good (a+S) k j)

def Full (p a k j : Nat) :=
  ∀ r, 0<r → p^r≤k+1 → p^r ∣ a+j

theorem full_of_loss {p a k j : Nat} (hp : Prime p) (ha : 0<a)
    (pass : Pass p a k j) (e : loss p a (k+1) ≠ 0) : Full p a k j := by
  have test := pass.resolve_left e
  intro r hr le
  have hq := high hp hr
  have pos : 0<hits (p^r) a (k+1) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    rw [formula hq]
    have := Nat.div_pos le (by omega)
    omega
  obtain ⟨i,hi,d⟩ := (occurs _ _ _).mp pos
  by_cases g : i=j
  · rw [← g];exact d
  have h := test i (by omega) g
  by_cases f : p^r ∣ a+j
  · exact f
  have v : val p (a+j)<r := Nat.lt_of_not_ge (fun t => f ((power hp (by omega)).mpr t))
  have dv := (power hp (by omega : 0<a+j)).mpr (Nat.le_refl _)
  have di := Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.le_of_lt v)) d
  have := (power hp (show 0<distance i j by unfold distance; omega)).mp ((dist_dvd dv).mpr di)
  omega

theorem congr_loss {p a b k : Nat} (_hp : Prime p)
    (h : ∀ q, 0<q → p^q≤k+1 → hits (p^q) a (k+1)=hits (p^q) b (k+1)) :
    loss p a (k+1)=loss p b (k+1) := by
  have aux (n : Nat) : sumTo (fun q => rowLoss (p^q) a (k+1)) n =
      sumTo (fun q => rowLoss (p^q) b (k+1)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sumTo,sumTo,ih]
      unfold rowLoss
      by_cases le : p^(n+1)≤k+1
      · rw [h (n+1) (by omega) le]
      simp [le]
  exact aux (k+1)

theorem same_loss {p a b k j : Nat} (hp : Prime p) (ha : Full p a k j)
    (hb : Full p b k j) : loss p a (k+1)=loss p b (k+1) := by
  apply congr_loss hp
  intro q hq le
  have h (m : Nat) : hits (p^q) a m=hits (p^q) b m := by
    induction m with
    | zero => rfl
    | succ i ih =>
      rw [hits,hits,ih]
      have t := (dist_dvd (i:=i) (ha q hq le)).symm.trans (dist_dvd (hb q hq le))
      by_cases d : p^q ∣ a+i
      · rw [if_pos d,if_pos (t.mp d)]
      rw [if_neg d,if_neg (fun e => d (t.mpr e))]
  exact h (k+1)

theorem loss_le {p k a S : Nat} (hp : Prime p) (hs : 0<S)
    (c : Common (k+1) S) : loss p a (k+1) ≤ val p S := by
  have aux (n : Nat) : sumTo (fun q => rowLoss (p^q) a (k+1)) n ≤ min n (val p S) := by
    induction n with
    | zero => simp [sumTo]
    | succ n ih =>
      rw [sumTo,rowLoss]
      split
      · next h =>
          have := (power hp hs).mp (c (p^(n+1)) (by have := high hp (show 0<n+1 by omega);omega) h.1)
          omega
      · omega
  exact Nat.le_trans (aux _) (Nat.min_le_right _ _)

theorem square_good {S k j : Nat} (hj : j≤k) (hs : 0<S)
    (c : Common (k+1) S) : Good (S*S-j) k j := by
  have h := Nat.le_of_dvd hs (c (k+1) (by omega) (by omega))
  have hh := Nat.mul_le_mul_left S hs
  intro p hp
  right
  intro i hi g
  have hd : 0<distance i j ∧ distance i j≤k+1 := by unfold distance;omega
  have := mono hp hd.1 hs (c _ hd.1 hd.2)
  have := loss_le (a:=S*S-j) hp hs c
  rw [show S*S-j+j=S*S by omega,vmul hp hs hs]
  omega

private theorem local_shift {p a k j S : Nat} (hp : Prime p) (ha : 0<a) (hj : j≤k)
    (hs : 0<S) (c : Common (k+1) S) (ok : Pass p (S-j) k j) :
    Pass p a k j ↔ Pass p (a+S) k j := by
  have h0 := Nat.le_of_dvd hs (c (k+1) (by omega) (by omega))
  have plus : S-j+j=S := by omega
  have fs : Full p (S-j) k j := by
    intro r hr le
    rw [plus]
    exact c _ (by have := high hp hr; omega) le
  have eq : loss p a (k+1)=loss p (a+S) (k+1) :=
    congr_loss hp (fun r hr le => stable (high hp hr) ha (.inl (c _ (by have := high hp hr;omega) le)))
  by_cases e : loss p a (k+1)=0
  · exact ⟨fun _ => .inl (eq.symm.trans e),fun _ => .inl e⟩
  have f : loss p (a+S) (k+1)≠0 := by omega
  constructor
  · intro u
    have he := same_loss hp (full_of_loss hp ha u e) fs
    have t := ok.resolve_left (by omega)
    right
    intro i hi g
    rw [← eq]
    apply (power hp (by omega : 0<a+S+j)).mp
    rw [show a+S+j=a+j+S by omega]
    apply Nat.dvd_add ((power hp (by omega)).mpr ((u.resolve_left e) i hi g))
    have v := t i hi g
    rw [plus,← he] at v
    exact (power hp hs).mpr v
  · intro u
    have he := same_loss hp (full_of_loss hp (by omega) u f) fs
    have t := ok.resolve_left (by omega)
    right
    intro i hi g
    rw [eq]
    have v := t i hi g
    rw [plus,← he] at v
    apply (power hp (by omega : 0<a+j)).mp
    apply (Nat.dvd_add_iff_left ((power hp hs).mpr v)).mpr
    rw [show a+j+S=a+S+j by omega]
    exact (power hp (by omega)).mpr ((u.resolve_left f) i hi g)

theorem period_iff_center {S k j : Nat} (hj : j≤k) (hs : 0<S)
    (c : Common (k+1) S) : Period k j S ↔ Good (S-j) k j := by
  constructor
  · intro per
    have h := Nat.le_of_dvd hs (c (k+1) (by omega) (by omega))
    have aux (r : Nat) : Good (S-j) k j ↔ Good (S-j+r*S) k j := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact ih.trans (per _ (by omega))
    apply (aux (S-1)).mpr
    rw [Nat.sub_mul,Nat.one_mul,show S-j+(S*S-S)=S*S-j by have := Nat.mul_le_mul_left S hs;omega]
    exact square_good hj hs c
  · intro g a ha
    exact ⟨fun h p hp => (local_shift hp ha hj hs c (g p hp)).mp (h p hp),
           fun h p hp => (local_shift hp ha hj hs c (g p hp)).mpr (h p hp)⟩

theorem period_iff_witness {S k j C : Nat} (hj : j≤k) (hs : 0<S) (c : Common (k+1) S)
    (hc : prodRange (S-j) (k+1)=fac (k+1)*C) :
    Period k j S ↔ Witness (S-j) k j C := by
  have h := Nat.le_of_dvd hs (c (k+1) (by omega) (by omega))
  exact (period_iff_center hj hs c).trans (witness_iff (by omega) hj hc).symm

#print axioms full_of_loss
#print axioms square_good
#print axioms period_iff_center
#print axioms period_iff_witness
end Deficit1063
