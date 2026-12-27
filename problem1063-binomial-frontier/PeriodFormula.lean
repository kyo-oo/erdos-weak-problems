import Center
namespace Deficit1063
open Ratio389 Exempt1063 Layers
set_option maxHeartbeats 2400000

private theorem peel_hits (q a m : Nat) :
    hits q a (m+1)=(if q ∣ a then 1 else 0)+hits q (a+1) m := by
  induction m with
  | zero => simp [hits]
  | succ m ih =>
    rw [hits,ih,show a+(m+1)=a+1+m by omega]
    conv => rhs; rw [hits]
    omega

private theorem split_hits {q a j : Nat} (hq : 1<q) (d : q ∣ a+j) (r : Nat) :
    hits q a (j+r+1)=hits q 1 j+hits q 1 r+1 := by
  induction j generalizing a with
  | zero =>
    rw [Nat.add_zero] at d
    rw [Nat.zero_add,peel_hits,if_pos d,Nat.add_comm a 1,← stable (d:=a) hq (by decide : 0<1) (.inl d),hits]
    omega
  | succ j ih =>
    have e : q ∣ a+1+j := by rw [show a+1+j=a+j.succ by omega];exact d
    rw [show j.succ+r+1=j+r+1+1 by omega,peel_hits,ih e]
    conv => rhs; rw [hits]
    have eq : q ∣ a ↔ q ∣ 1+j := by
      rw [show 1+j=j.succ by omega]
      exact ⟨fun f => (Nat.dvd_add_iff_right f).mpr d,
        fun f => (Nat.dvd_add_iff_left f).mpr d⟩
    by_cases g : q ∣ a
    · rw [if_pos g,if_pos (eq.mp g)]; omega
    rw [if_neg g,if_neg (fun f => g (eq.mpr f))]; omega

private theorem origin {q : Nat} (hq : 1<q) (m : Nat) : hits q 1 m=m/q := by
  simpa using floor_count hq 0 m

private theorem row {q a j r : Nat} (ha : 0<a) (hq : 1<q)
    (d : q≤j+r+1 → q ∣ a+j) :
    rowLoss q a (j+r+1)+hits q 1 j+hits q 1 r=hits q 1 (j+r+1) := by
  by_cases le : q≤j+r+1
  · have u := split_hits hq (d le) r
    have m := diff hq ha (by decide : 0<1) (j+r+1)
    have v : (j+r+1)/q≤hits q a (j+r+1) := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
      rw [formula hq]; omega
    rw [origin hq (j+r+1)] at m ⊢
    rw [rowLoss]
    split <;> omega
  · rw [rowLoss,if_neg (by omega : ¬(q≤j+r+1 ∧ hits q a (j+r+1)=(j+r+1)/q)),
        origin hq,origin hq,origin hq,Nat.div_eq_of_lt (by omega : j<q),
        Nat.div_eq_of_lt (by omega : r<q),Nat.div_eq_of_lt (by omega : j+r+1<q)]

private theorem depth_fac {p b n : Nat} (hp : Prime p) (h : n≤b) :
    val p (fac n)=sumTo (fun u => hits (p^u) 1 n) b := by
  rw [fac_eq]
  exact product_layers hp (by decide) n b (fun i hi => by
    have := Reduced677.depth hp (by omega : 0<1+i)
    omega)

theorem center_formula {p a j r : Nat} (hp : Prime p) (ha : 0<a)
    (full : Full p a (j+r) j) :
    loss p a (j+r+1)+val p (fac j)+val p (fac r)=val p (fac (j+r+1)) := by
  have h (b : Nat) :
      sumTo (fun u => rowLoss (p^u) a (j+r+1)) b+
      sumTo (fun u => hits (p^u) 1 j) b+
      sumTo (fun u => hits (p^u) 1 r) b =
      sumTo (fun u => hits (p^u) 1 (j+r+1)) b := by
    induction b with
    | zero => rfl
    | succ b ih =>
      simp only [sumTo]
      have := row (j:=j) (r:=r) ha (high hp (show 0<b+1 by omega)) (full _ (by omega))
      omega
  rw [depth_fac hp (show j≤j+r+1 by omega),depth_fac hp (show r≤j+r+1 by omega),
      depth_fac hp (Nat.le_refl (j+r+1))]
  exact h (j+r+1)

private theorem fp (n : Nat) : 0<fac n := by rw [fac_eq];exact pos (by decide) n

def Test (j r S : Nat) :=
  ∀ d, 0<d → d≤max j r → fac (j+r+1)*d ∣ S*fac j*fac r

theorem period_iff_test {j r S : Nat} (hs : 0<S) (c : Common (j+r+1) S) :
    Period (j+r) j S ↔ Test j r S := by
  rw [period_iff_center (by omega) hs c]
  have h := Nat.le_of_dvd hs (c (j+r+1) (by omega) (by omega))
  have plus : S-j+j=S := by omega
  have full (p : Nat) (hp : Prime p) : Full p (S-j) (j+r) j := by
    intro u hu le
    rw [plus]
    exact c _ (by have := high hp hu;omega) le
  have eq (p d : Nat) (hp : Prime p) (hd : 0<d) :
      val p (fac (j+r+1)*d)≤val p (S*fac j*fac r) ↔
      val p d+loss p (S-j) (j+r+1)≤val p (S-j+j) := by
    rw [vmul hp (fp _) hd,vmul hp (Nat.mul_pos hs (fp _)) (fp _),vmul hp hs (fp _),plus]
    have := center_formula hp (by omega) (full p hp)
    omega
  constructor
  · intro g d hd le
    apply dvd_all (Nat.mul_pos (fp _) hd) (Nat.mul_pos (Nat.mul_pos hs (fp _)) (fp _))
    intro p hp
    apply (eq p d hp hd).mpr
    rcases g p hp with e|u
    · rw [plus,e,Nat.add_zero]
      exact mono hp hd hs (c d hd (by omega))
    by_cases b : d≤j
    · have := u (j-d) (by omega) (by omega)
      rw [show distance (j-d) j=d by unfold distance;omega] at this
      exact this
    have := u (j+d) (by omega) (by omega)
    rw [show distance (j+d) j=d by unfold distance;omega] at this
    exact this
  · intro test p hp
    right
    intro i hi g
    have hd : 0<distance i j ∧ distance i j≤max j r := by unfold distance;omega
    exact (eq p _ hp hd.1).mp (mono hp (Nat.mul_pos (fp _) hd.1)
      (Nat.mul_pos (Nat.mul_pos hs (fp _)) (fp _)) (test _ hd.1 hd.2))

#print axioms center_formula
#print axioms period_iff_test
end Deficit1063
