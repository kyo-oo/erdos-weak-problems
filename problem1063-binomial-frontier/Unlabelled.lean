import Mask
namespace Deficit1063
open Ratio389 Exempt1063 Layers
set_option maxHeartbeats 2800000

def AnyGood (a k : Nat) := ∃ j, j≤k ∧ Good a k j
def AnyPeriod (k S : Nat) := ∀ a, 0<a → (AnyGood a k ↔ AnyGood (a+S) k)

private theorem forced {p a K : Nat} (hp : Prime p) (ha : 0<a) (hk : 0<K) :
    val p K ≤ loss p a K := by
  have aux (n : Nat) (h : n≤val p K) :
      sumTo (fun j => rowLoss (p^j) a K) n=n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have d := (power hp hk).mpr h
      have g := high hp (show 0<n+1 by omega)
      have e : hits (p^(n+1)) a K=K/(p^(n+1)) := by
        obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
        rw [formula g,Nat.mod_eq_zero_of_dvd d]
        simp only [Nat.add_zero]
        rw [if_neg (Nat.not_le.mpr (Nat.mod_lt b (by omega))),Nat.add_zero]
      rw [sumTo,ih (by omega),rowLoss,if_pos ⟨Nat.le_of_dvd hk d,e⟩]
  have grow (r : Nat) (hr : val p K≤r) :
      val p K≤sumTo (fun j => rowLoss (p^j) a K) r := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases e : r+1=val p K
      · rw [e,aux _ (by omega)];omega
      have := ih (by omega)
      rw [sumTo];omega
  exact grow K (Nat.le_of_lt (Reduced677.depth hp hk))

theorem exception {a k j : Nat} (ha : 0<a) (hk : 0<k) (_hj : j≤k)
    (h : Good a k j) : k+1 ∣ a+j := by
  apply dvd_all (by omega) (by omega)
  intro p hp
  have := forced hp ha (by omega : 0<k+1)
  rcases h p hp with e|g
  · omega
  by_cases e : j=0
  · have := g 1 (by omega) (by omega);omega
  have := g 0 (by omega) (by omega);omega

private theorem unique {a b K : Nat} (_hk : 0<K) (x y : Nat) (hx : x<K) (hy : y<K)
    (d : K ∣ b) (e : K ∣ a+x) (f : K ∣ a+b+y) : x=y := by
  have g := (Nat.dvd_add_iff_left d).mpr (show K ∣ a+y+b by rw [show a+y+b=a+b+y by omega];exact f)
  by_cases h : x<y
  · have q := Nat.dvd_sub g e
    rw [show a+y-(a+x)=y-x by omega] at q
    have := Nat.le_of_dvd (by omega) q;omega
  by_cases i : y<x
  · have q := Nat.dvd_sub e g
    rw [show a+x-(a+y)=x-y by omega] at q
    have := Nat.le_of_dvd (by omega) q;omega
  omega

theorem recover {k S : Nat} (hk : 0<k) (per : AnyPeriod k S)
    (h : k+1 ∣ S) : AllPeriod k S := by
  intro j hj a ha
  constructor
  · intro u
    obtain ⟨i,hi,g⟩ := (per a ha).mp ⟨j,hj,u⟩
    have e := unique (K:=k+1) (by omega) j i (by omega) (by omega) h
      (exception ha hk hj u) (exception (by omega) hk hi g)
    rw [e];exact g
  · intro u
    obtain ⟨i,hi,g⟩ := (per a ha).mpr ⟨j,hj,u⟩
    have e := unique (K:=k+1) (by omega) i j (by omega) (by omega) h
      (exception ha hk hi g) (exception (by omega) hk hj u)
    rw [← e];exact g

theorem multiples {k S : Nat} (per : AnyPeriod k S) (r : Nat) : AnyPeriod k (r*S) := by
  intro a ha
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ih.trans (per _ (by omega))

private theorem exceptional {k S : Nat} (hk : 1<k) (hs : 0<S) (per : AnyPeriod k S)
    (ne : ¬ k+1 ∣ S) : Prime (k+1) ∧ Nat.Coprime S (k+1) ∧ 2 ∣ S := by
  let K := k+1
  let g := Nat.gcd K S
  have hK : 2<K := by unfold K;omega
  have ld : g ∣ K := Nat.gcd_dvd_left _ _
  have rd : g ∣ S := Nat.gcd_dvd_right _ _
  have hg : 0<g := Nat.gcd_pos_of_pos_left S (by omega)
  let u := K/g
  let v := S/g
  have eq : g*u=K := Nat.mul_div_cancel' ld
  have es : g*v=S := Nat.mul_div_cancel' rd
  have co : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have gt : 2≤u := by
    have up : 0<u := Nat.pos_of_mul_pos_left (show 0<g*u by omega)
    by_cases e : u=0 ∨ u=1
    · rcases e with e|e
      · rw [e,Nat.mul_zero] at eq;omega
      · rw [e,Nat.mul_one] at eq
        exact (ne (show K ∣ S by rw [← eq];exact rd)).elim
    omega
  have uv : u*S=K*v := by rw [← es,← eq];grind
  have kl : k+1 ∣ u*S := ⟨v,uv⟩
  have all := (mask_period (Nat.mul_pos (show 0<u by omega) hs) (show 0<k by omega)).mp
    (recover (by omega) (multiples per u) kl)
  have good (d : Nat) (hd : 0<d) (dl : 2*d≤K) : d ∣ v := by
    have f := all K d (by omega) (Nat.le_refl _) hd dl
    rw [uv] at f
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) f
  obtain ⟨p,hp,dp⟩ := factor u gt
  have h2 := hp.1
  have dv : p ∣ K := Nat.dvd_trans dp (show u ∣ K by rw [← eq]; exact Nat.dvd_mul_left _ _)
  have pl : K<2*p := by
    by_cases e : 2*p≤K
    · have dg := Nat.dvd_gcd dp (good p (by omega) e)
      rw [co.gcd_eq_one] at dg
      have := Nat.dvd_one.mp dg;omega
    omega
  have ep : K=p := Nat.eq_of_dvd_of_lt_two_mul (by omega) dv pl
  have hprime : Prime K := ep.symm ▸ hp
  have notd : ¬ K ∣ S := ne
  have cp := cop hprime notd
  have ee := all 2 1 (by decide) (by omega) (by decide) (by omega)
  rw [Nat.mul_one] at ee
  have gu : K=u := by
    have := Nat.le_of_dvd (show 0<u by omega) dp
    have := Nat.le_of_dvd (show 0<K by omega) (show u ∣ K by rw [← eq];exact Nat.dvd_mul_left _ _)
    omega
  have odd : u%2=1 := by
    by_cases e : 2 ∣ K
    · have := hprime.2 2 e;omega
    omega
  have c2 : Nat.Coprime 2 u := by rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,odd];decide
  exact ⟨hprime,cp.symm,c2.dvd_of_dvd_mul_left ee⟩

private theorem signed (a b : Nat) :
    ∃ i j, a*i=b*j+Nat.gcd a b ∨ b*j=a*i+Nat.gcd a b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases e : a=0
    · subst a; exact ⟨0,1,.inr (by simp)⟩
    obtain ⟨i,j,h⟩ := ih (b%a) (Nat.mod_lt _ (by omega)) a
    have hd := Nat.div_add_mod b a
    rw [Nat.gcd_rec]
    refine ⟨j+b/a*i,i,?_⟩
    rcases h with h|h
    · right
      calc b*i = (a*(b/a)+b%a)*i := by rw [hd]
           _ = _ := by rw [Nat.add_mul,h]; grind
    · left
      rw [show b*i=a*(b/a)*i+b%a*i by rw [← Nat.add_mul,hd]]
      grind


private theorem two : Prime 2 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide) hd
  have h : d ≠ 0 := by intro e; subst d; contradiction
  omega


private theorem odd_start {a k j : Nat} (ha : 0<a) (h : a%2=1)
    (hk : 0<k) (g : Good a k j) : 2 ∣ a+j := by
  have e := formula (by decide : 1<2) (a-1) (k+1)
  rw [show a-1+1=a by omega,if_neg (by omega : ¬(2≤(a-1)%2+(k+1)%2))] at e
  have pos (n : Nat) (hn : 0<n) :
      0<sumTo (fun i => rowLoss (2^i) a (k+1)) n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases f : n=0
      · subst n
        rw [sumTo,sumTo,Nat.pow_one,rowLoss,if_pos ⟨by omega,e⟩];omega
      have := ih (by omega)
      rw [sumTo];omega
  have d : 0<loss 2 a (k+1) := pos _ (by omega)
  exact full_of_loss two ha (g 2 two) (by omega) 1 (by decide) (by rw [Nat.pow_one];omega)

private theorem base (K : Nat) : ∃ M, 0<M ∧ Common K M := by
  induction K with
  | zero => exact ⟨1,by decide,fun i hi hl => by omega⟩
  | succ K ih =>
    obtain ⟨M,hM,c⟩ := ih
    refine ⟨M*(K+1),Nat.mul_pos hM (by omega),?_⟩
    intro i hi le
    by_cases e : i=K+1
    · rw [e];exact Nat.dvd_mul_left _ _
    exact Nat.dvd_mul_right_of_dvd (c i hi (by omega)) _

theorem any_iff_mask {k S : Nat} (hk : 1<k) (hs : 0<S) :
    AnyPeriod k S ↔ AllPeriod k S := by
  constructor
  · intro per
    apply recover (by omega) per
    by_cases g : k+1 ∣ S
    · exact g
    exfalso
    obtain ⟨_,co,even⟩ := exceptional hk hs per g
    obtain ⟨u,v,eq⟩ := signed S (k+1)
    rw [co.gcd_eq_one,Nat.mul_comm S u] at eq
    obtain ⟨M,hM,c⟩ := base (k+1)
    have h1 := Nat.le_of_dvd hM (c (k+1) (by omega) (by omega))
    have h2 := Nat.mul_le_mul_left M hM
    let a := M*M-1
    have ha : 0<a := by unfold a;omega
    have good : AnyGood a k := ⟨1,by omega,square_good (by omega) hM c⟩
    obtain ⟨j,hj,pass⟩ := (multiples per u a ha).mp good
    have ha1 : a+1=M*M := by unfold a;omega
    have ha2 : 2 ∣ a+1 := by rw [ha1];exact Nat.dvd_mul_right_of_dvd (c 2 (by decide) (by omega)) _
    have h3 := Nat.dvd_mul_left_of_dvd even u
    have h4 := odd_start (by omega) (by omega) (by omega) pass
    have dv := exception (by omega) (by omega) hj pass
    have mult : k+1 ∣ (a+1)+(k+1)*v := by
      rw [ha1]
      exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd (c _ (by omega) (Nat.le_refl _)) _) (Nat.dvd_mul_right _ _)
    rcases eq with e|e
    · have h5 := Nat.dvd_sub dv mult
      rw [show a+u*S+j-(a+1+(k+1)*v)=j by omega] at h5
      have := Nat.le_of_dvd (show 0<j by omega) h5
      omega
    · by_cases e' : j<2
      · have h5 := Nat.dvd_sub mult dv
        rw [show a+1+(k+1)*v-(a+u*S+j)=2-j by omega] at h5
        have := Nat.le_of_dvd (show 0<2-j by omega) h5
        omega
      have h5 := Nat.dvd_sub dv mult
      rw [show a+u*S+j-(a+1+(k+1)*v)=j-2 by omega] at h5
      have := Nat.le_of_dvd (show 0<j-2 by omega) h5
      omega
  · intro h a ha
    exact ⟨fun ⟨j,hj,g⟩ => ⟨j,hj,(h j hj a ha).mp g⟩,
      fun ⟨j,hj,g⟩ => ⟨j,hj,(h j hj a ha).mpr g⟩⟩

theorem any_iff_products {k S : Nat} (hk : 1<k) (hs : 0<S) :
    AnyPeriod k S ↔ Products (k+1) S :=
  (any_iff_mask hk hs).trans (mask_period hs (by omega))

#print axioms exception
#print axioms any_iff_mask
#print axioms any_iff_products
end Deficit1063
