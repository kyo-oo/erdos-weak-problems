import PeriodFormula
/- Least simultaneous period of the binomial exception indicators.
The period is expressed by every product i*d where 1≤i≤K and
1≤d≤floor(K/2), with K=k+1. -/
namespace Deficit1063
open Layers Exempt1063 Ratio389
set_option maxHeartbeats 2800000

def AllPeriod (k S : Nat) := ∀ j, j≤k → Period k j S
def Products (K S : Nat) := ∀ i d, 0<i → i≤K → 0<d → 2*d≤K → i*d ∣ S

private theorem sum_mono {f : Nat → Nat} {n m : Nat} (h : n≤m) :
    sumTo f n ≤ sumTo f m := by
  induction m with
  | zero => rw [show n=0 by omega];omega
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e];omega
    rw [sumTo]
    have := ih (by omega)
    omega

private theorem many {p K a t : Nat} (hp : Prime p) (ha : 0<a)
    (le : p^t≤K) (dv : p^t ∣ a-1) : t≤loss p a K := by
  have h (n : Nat) (hn : n≤t) : sumTo (fun j => rowLoss (p^j) a K) n=n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have g := Nat.pow_dvd_pow p hn
      have d := Nat.dvd_trans g dv
      have hh := high hp (show 0<n+1 by omega)
      have hl := Nat.le_trans (Nat.pow_le_pow_right (show 0<p by have := hp.1; omega) hn) le
      have e : hits (p^(n+1)) a K=K/(p^(n+1)) := by
        have eq := formula hh (a-1) K
        rw [show a-1+1=a by omega,Nat.mod_eq_zero_of_dvd d,Nat.zero_add,
          if_neg (Nat.not_le.mpr (Nat.mod_lt _ (by omega))),Nat.add_zero] at eq
        exact eq
      rw [sumTo,ih (by omega),rowLoss,if_pos ⟨hl,e⟩]
  have ht : t≤K := by
    by_cases e : K<t
    · have := length_power hp e;omega
    omega
  exact Nat.le_trans (Nat.le_of_eq (h t (by omega)).symm) (sum_mono ht)

private theorem limit {p a K t : Nat} (_hp : Prime p)
    (h : ∀ n, t<n → rowLoss (p^n) a K=0) : loss p a K≤t := by
  have aux (n : Nat) : sumTo (fun j => rowLoss (p^j) a K) n≤min n t := by
    induction n with
    | zero => simp [sumTo]
    | succ n ih =>
      rw [sumTo]
      by_cases e : t<n+1
      · rw [h _ e]; omega
      rw [rowLoss];split <;> omega
  exact Nat.le_trans (aux _) (Nat.min_le_right _ _)

private theorem common_fac (K : Nat) : Common K (fac K) := by
  induction K with
  | zero => intro i hi h;omega
  | succ K ih =>
    intro i hi h
    rw [fac]
    by_cases e : i=K+1
    · rw [e];exact Nat.dvd_mul_left _ _
    exact Nat.dvd_mul_right_of_dvd (ih i hi (by omega)) _

private theorem necessary {k S : Nat} (hs : 0<S) (h : AllPeriod k S) :
    Products (k+1) S := by
  intro i d hi le hd sm
  let M := fac (k+1)
  have cm : Common (k+1) M := common_fac _
  have hm : 0<M := by unfold M;rw [fac_eq];exact pos (by decide) _
  have hx := Nat.le_of_dvd hm (cm (k+1) (by omega) (by omega))
  have hx' := Nat.mul_le_mul_left M hm
  have had : i*d ∣ M*M := Nat.mul_dvd_mul (cm i hi le) (cm d hd (by omega))
  have sum : i*d ∣ M*M+S := by
    apply dvd_all (Nat.mul_pos hi hd) (by omega)
    intro p hp
    rw [vmul hp hi hd]
    let t := max (val p i) (val p d)
    have hq : p^t ≤ k+1 := by
      have x := Nat.le_of_dvd hi ((power hp hi).mpr (Nat.le_refl _))
      have y := Nat.le_of_dvd hd ((power hp hd).mpr (Nat.le_refl _))
      unfold t
      by_cases g : val p i≤val p d
      · rw [Nat.max_eq_right g];omega
      rw [Nat.max_eq_left (by omega : val p d≤val p i)];omega
    have pq : 0<p^t := Nat.pow_pos (by have := hp.1; omega)
    let j := (M*M+S-1)%(p^t)
    have hj : j≤k := by have := Nat.mod_lt (M*M+S-1) pq;unfold j;omega
    let a := M*M-j+S
    have ha : 0<a := by unfold a;omega
    have eq : a+j=M*M+S := by unfold a;omega
    have dv : p^t ∣ a-1 := by
      have f : p^t*((M*M+S-1)/p^t)+j=M*M+S-1 := Nat.div_add_mod _ _
      exact ⟨(M*M+S-1)/p^t,by omega⟩
    have cnt := many hp ha hq dv
    have good : Good a k j := (h j hj (M*M-j) (by omega)).mp (square_good hj hm cm)
    by_cases e : loss p a (k+1)=0
    · unfold t at cnt; omega
    have u := (good p hp).resolve_left e
    have cap : val p d + loss p a (k+1)≤val p (a+j) := by
      by_cases g : d≤j
      · have := u (j-d) (by omega) (by omega)
        rw [show distance (j-d) j=d by unfold distance;omega] at this
        exact this
      have := u (j+d) (by omega) (by omega)
      rw [show distance (j+d) j=d by unfold distance;omega] at this
      exact this
    rw [eq] at cap
    unfold t at cnt
    omega
  exact (Nat.dvd_add_iff_right had).mpr sum

private theorem two_hits {q a i j k : Nat} (hi : i<k) (hj : j<k) (ne : i≠j)
    (di : q ∣ a+i) (dj : q ∣ a+j) : 2≤hits q a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [hits]
    by_cases f : i=k
    · subst i
      have := (occurs q a k).mpr ⟨j,by omega,dj⟩
      rw [if_pos di]; omega
    by_cases g : j=k
    · subst j
      have := (occurs q a k).mpr ⟨i,by omega,di⟩
      rw [if_pos dj]; omega
    have := ih (by omega) (by omega)
    omega

private theorem doubled {p t u : Nat} (hp : Prime p) (h : t<u) : 2*p^t ≤ p^u := by
  have g := Nat.pow_le_pow_right (show 0<p by have := hp.1;omega) (show t+1≤u by omega)
  rw [Nat.pow_succ,Nat.mul_comm] at g
  exact Nat.le_trans (Nat.mul_le_mul_right _ hp.1) g

theorem loss_power {p a K : Nat} (hp : Prime p) (hk : 0<K) :
    p^(loss p a K)≤K := by
  let t := loss p a K
  by_cases e : t=0
  · change p^t≤K
    rw [e,Nat.pow_zero]; omega
  by_cases g : p^t≤K
  · exact g
  have h : t≤t-1 := by
    apply limit hp
    intro n hn
    have := Nat.pow_le_pow_right (show 0<p by have := hp.1;omega) (show t≤n by omega)
    rw [rowLoss,if_neg (by omega : ¬ (p^n≤K ∧ hits (p^n) a K=K/p^n))]
  omega

private theorem sufficient {k S : Nat} (hs : 0<S) (hk : 0<k)
    (prod : Products (k+1) S) : AllPeriod k S := by
  have c : Common (k+1) S := by
    intro i hi le
    have := prod i 1 hi le (by omega) (by omega)
    rw [Nat.mul_one] at this
    exact this
  have hs' := Nat.le_of_dvd hs (c (k+1) (by omega) (by omega))
  intro j hj
  apply (period_iff_center hj hs c).mpr
  intro p hp
  right
  intro i hi g
  let v := val p (distance i j)
  let t := loss p (S-j) (k+1)
  have hd : 0<distance i j ∧ distance i j≤k := by unfold distance; omega
  have dv : p^v ∣ distance i j := (power hp hd.1).mpr (Nat.le_refl _)
  have hv := Nat.le_trans (Nat.le_of_dvd hd.1 dv) hd.2
  have ht : p^t≤k+1 := loss_power hp (by omega)
  have hp0 : 0<p := by have := hp.1;omega
  rw [show S-j+j=S by omega]
  apply (power hp hs).mp
  change p^(v+t) ∣ S
  rw [Nat.pow_add]
  by_cases f : 2*p^v≤k+1
  · rw [Nat.mul_comm]
    exact prod _ _ (Nat.pow_pos hp0) ht (Nat.pow_pos hp0) f
  have v0 : 0<v := by
    by_cases z : v=0
    · rw [z,Nat.pow_zero] at f;omega
    omega
  have tv : t≤v-1 := by
    apply limit hp
    intro n hn
    by_cases z : n=v
    · subst n
      have d : p^v ∣ S-j+j := by rw [show S-j+j=S by omega]; exact c _ (Nat.pow_pos hp0) (by omega)
      have cnt := two_hits (by omega : i<k+1) (by omega : j<k+1) g ((dist_dvd d).mp dv) d
      have one : (k+1)/p^v=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [rowLoss,if_neg (by omega : ¬(p^v≤k+1 ∧ hits (p^v) (S-j) (k+1)=(k+1)/p^v))]
    have := doubled hp (by omega : v<n)
    rw [rowLoss,if_neg (by omega : ¬ (p^n≤k+1 ∧ hits (p^n) (S-j) (k+1)=(k+1)/p^n))]
  have := doubled hp (by omega : t<v)
  exact prod _ _ (Nat.pow_pos hp0) (by omega) (Nat.pow_pos hp0) (by omega)

/-- Full period classification. The mask records all K answers to
the question whether every position except the chosen one divides
the binomial coefficient. -/
theorem mask_period {k S : Nat} (hs : 0<S) (hk : 0<k) :
    AllPeriod k S ↔ Products (k+1) S :=
  ⟨necessary hs,sufficient hs hk⟩

#print axioms loss_power
#print axioms mask_period
end Deficit1063
