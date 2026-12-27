import Ratio
/- Prime-power counting for the consecutive product in Ratio389.
The exponent is obtained by stripping copies of the prime, as in
the pure-power arguments of Neighbors413. -/
namespace Layers
open Ratio389
set_option maxHeartbeats 1600000
def Prime (p : Nat) := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem cop {p k : Nat} (hp : Prime p) (hk : ¬ p ∣ k) : p.Coprime k := by
  rcases hp.2 _ (Nat.gcd_dvd_left p k) with h|h
  · exact h
  · exact (hk (h ▸ Nat.gcd_dvd_right p k)).elim

theorem factor (n : Nat) (h : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : Prime n
    · exact ⟨n, hn, Nat.dvd_refl _⟩
    unfold Prime at hn
    have ex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro e
      apply hn
      refine ⟨h, fun d hd => ?_⟩
      by_cases h1 : d = 1
      · exact .inl h1
      · exact .inr (Classical.byContradiction fun h2 => e ⟨d, hd, h1, h2⟩)
    obtain ⟨d, hd, h1, h2⟩ := ex
    have h3 := Nat.le_of_dvd (by omega) hd
    have h4 : d ≠ 0 := by intro e; subst d; simp at hd; omega
    obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
    exact ⟨p, hp, Nat.dvd_trans hpd hd⟩


private theorem strip {p x : Nat} (hp : 2≤p) (hx : 0<x) :
    ∃ e u, x=p^e*u ∧ ¬ p ∣ u := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases d : p ∣ x
    · obtain ⟨v,hv⟩ := d
      have h := Nat.mul_le_mul_right v hp
      have hv0 : 0<v := by by_cases e : v=0; rw [e,Nat.mul_zero] at hv; omega; omega
      obtain ⟨e,u,hu,nd⟩ := ih v (by omega) hv0
      exact ⟨e+1,u,by rw [hv,hu,Nat.pow_succ]; grind,nd⟩
    · exact ⟨0,x,by simp,d⟩

noncomputable def val (p x : Nat) : Nat :=
  if h : 2≤p ∧ 0<x then Classical.choose (strip h.1 h.2) else 0

theorem repr {p x : Nat} (hp : Prime p) (hx : 0<x) :
    ∃ u, x=p^(val p x)*u ∧ ¬ p ∣ u := by
  unfold val
  rw [dif_pos (show 2≤p ∧ 0<x from ⟨hp.1,hx⟩)]
  exact Classical.choose_spec (strip hp.1 hx)

theorem power {p x e : Nat} (hp : Prime p) (hx : 0<x) :
    p^e ∣ x ↔ e≤val p x := by
  obtain ⟨u,hu,hnu⟩ := repr hp hx
  constructor
  · intro d
    by_cases h : val p x<e
    · have v := Nat.dvd_trans (Nat.pow_dvd_pow p h) d
      rw [Nat.pow_succ] at v
      have w : p^(val p x)*p ∣ p^(val p x)*u := by rw [← hu]; exact v
      exact (hnu (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by have := hp.1;omega)) w)).elim
    omega
  · exact fun h => Nat.dvd_trans (Nat.pow_dvd_pow p h) ⟨u,hu⟩

theorem value_of {p x e u : Nat} (hp : Prime p) (hx : 0<x)
    (eq : x=p^e*u) (nd : ¬p ∣ u) : val p x=e := by
  have h := (power (e:=e) hp hx).mp ⟨u,eq⟩
  by_cases g : e<val p x
  · have d := (power (e:=e+1) hp hx).mpr g
    rw [eq,Nat.pow_succ] at d
    exact (nd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by have := hp.1;omega)) d)).elim
  omega

theorem vmul {p x y : Nat} (hp : Prime p) (hx : 0<x) (hy : 0<y) :
    val p (x*y)=val p x+val p y := by
  obtain ⟨u,hu,nu⟩ := repr hp hx
  obtain ⟨v,hv,nv⟩ := repr hp hy
  apply value_of (u:=u*v) hp (Nat.mul_pos hx hy)
  · rw [Nat.pow_add]
    calc
      _ = p^val p x*u*(p^val p y*v) := by exact (congrArg (· * y) hu).trans (congrArg (p^val p x*u * ·) hv)
      _ = _ := by grind
  · exact fun d => nv ((cop hp nu).dvd_of_dvd_mul_left d)

theorem mono {p x y : Nat} (hp : Prime p) (hx : 0<x) (hy : 0<y)
    (d : x ∣ y) : val p x≤val p y :=
  (power hp hy).mp (Nat.dvd_trans ((power hp hx).mpr (Nat.le_refl _)) d)

theorem dvd_all {x y : Nat} (hx : 0<x) (hy : 0<y)
    (h : ∀ p, Prime p → val p x ≤ val p y) : x ∣ y := by
  let g := Nat.gcd x y
  have dg : g ∣ x := Nat.gcd_dvd_left _ _
  obtain ⟨r,hr⟩ := dg
  by_cases e : r=1
  · rw [e,Nat.mul_one] at hr
    have d : g ∣ y := Nat.gcd_dvd_right _ _
    exact hr.symm ▸ d
  have gp := Nat.pos_of_mul_pos_right (show 0<g*r by omega)
  have rp := Nat.pos_of_mul_pos_left (show 0<g*r by omega)
  obtain ⟨p,hp,d⟩ := factor r (by omega)
  have hd : 1≤val p r := (power hp rp).mp (by rw [Nat.pow_one]; exact d)
  have eq : val p x=val p g+val p r := by
    calc
      _ = val p (g*r) := congrArg (val p) hr
      _ = _ := vmul hp gp rp
  have z := (power (e:=val p x) hp hx).mpr (Nat.le_refl _)
  have w := (power hp hy).mpr (h p hp)
  have := (power hp gp).mp (Nat.dvd_gcd z w)
  omega

def hits (q n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => hits q n k + if q ∣ n+k then 1 else 0

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | e+1 => sumTo f e + f (e+1)

theorem count_prefix (e b : Nat) (h : b≤e) :
    sumTo (fun i => if i≤b then 1 else 0) e=b := by
  have aux (r : Nat) : sumTo (fun i => if i≤b then 1 else 0) r=min b r := by
    induction r with
    | zero => simp [sumTo]
    | succ r ih => rw [sumTo,ih]; split <;> omega
  rw [aux]; omega

theorem product_layers {p n : Nat} (hp : Prime p) (hn : 0<n) (k e : Nat)
    (he : ∀ i, i<k → val p (n+i)≤e) :
    val p (prodRange n k)=sumTo (fun j => hits (p^j) n k) e := by
  induction k with
  | zero =>
    have a : val p 1=0 := value_of (u:=1) hp (by decide) (by simp)
      (fun d => by have := Nat.dvd_one.mp d; have := hp.1; omega)
    have b (r : Nat) : sumTo (fun j => hits (p^j) n 0) r=0 := by
      induction r with
      | zero => rfl
      | succ r ih => rw [sumTo,ih,hits]
    rw [prodRange,a,b]
  | succ k ih =>
    have hx : 0<n+k := by omega
    have aux (r : Nat) : sumTo (fun j => hits (p^j) n (k+1)) r =
        sumTo (fun j => if j≤val p (n+k) then 1 else 0) r +
        sumTo (fun j => hits (p^j) n k) r := by
      induction r with
      | zero => rfl
      | succ r ih =>
        simp only [sumTo]
        rw [ih,hits]
        by_cases g : r+1 ≤ val p (n+k)
        · rw [if_pos ((power hp hx).mpr g),if_pos g]; omega
        · rw [if_neg (fun d => g ((power hp hx).mp d)),if_neg g]; omega
    rw [prodRange,vmul hp hx (pos hn k),ih (fun i hi => he i (by omega)),aux,
      count_prefix _ _ (he k (by omega))]

#print axioms dvd_all
#print axioms product_layers
end Layers
