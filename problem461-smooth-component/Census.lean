import CountPeriod
import Period13
namespace Collision461
set_option maxHeartbeats 1600000

def Smooth (t s : Nat) := ∀ p, Prime p → p ∣ s → p<t
def Largest (t x s : Nat) :=
  s ∣ x ∧ Smooth t s ∧ ∀ d, d ∣ x → Smooth t d → d ∣ s

private theorem cop {p k : Nat} (hp : Prime p) (hk : ¬ p ∣ k) : p.Coprime k := by
  rcases hp.2 _ (Nat.gcd_dvd_left p k) with h|h
  · exact h
  · exact (hk (h ▸ Nat.gcd_dvd_right p k)).elim

private theorem factor (n : Nat) (h : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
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


private theorem two : Prime 2 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide) hd
  have h : d ≠ 0 := by intro e; subst d; contradiction
  omega

private theorem small {t s u v : Nat} (ht : 2<t) (hu : Rough t u) (hv : Rough t v)
    (h : s*u<s*v) : s*u+2*s ≤ s*v := by
  have h1 := hu _ two ht
  have h2 := hv _ two ht
  have := Nat.lt_of_mul_lt_mul_left h
  have he := Nat.mul_le_mul_left s (show u+2 ≤ v by omega)
  rw [Nat.mul_add,Nat.mul_comm s 2] at he
  exact he


private theorem extract {t s x u : Nat} (hx : 0<x) (e : x=s*u)
    (hs : Smooth t s) (ru : Rough t u) : Largest t x s := by
  refine ⟨⟨u,e⟩,hs,?_⟩
  intro d hd sm
  have h0 : 0<d := by by_cases a : d=0; subst d; simp at hd; omega; omega
  have co : Nat.Coprime d u := by
    have h := Nat.gcd_dvd_left d u
    have hg : Nat.gcd d u ≠ 0 := by intro a; rw [a] at h; simp at h; omega
    by_cases he : Nat.gcd d u = 1
    · exact he
    obtain ⟨q,hq,hqd⟩ := factor (Nat.gcd d u) (by omega)
    exact (ru q hq (sm q hq (Nat.dvd_trans hqd h))
      (Nat.dvd_trans hqd (Nat.gcd_dvd_right d u))).elim
  rw [e] at hd
  exact co.dvd_of_dvd_mul_right hd

private theorem components (t x : Nat) (hx : 0<x) :
    ∃ s u, x=s*u ∧ Smooth t s ∧ Rough t u := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ p, Prime p ∧ p<t ∧ p ∣ x
    · obtain ⟨p,hp,hl,k,hk⟩ := e
      have h0 := hp.1
      have hk' : 0<k := by by_cases a : k=0; rw [a,Nat.mul_zero] at hk; omega; omega
      have := Nat.mul_le_mul_right k h0
      obtain ⟨s,u,eq,hs,hu⟩ := ih k (by omega) hk'
      refine ⟨p*s,u,by rw [hk,eq,Nat.mul_assoc],?_,hu⟩
      intro q hq d
      by_cases f : q ∣ p
      · rcases hp.2 q f with f|f <;> have := hq.1 <;> omega
      exact hs q hq ((cop hq f).dvd_of_dvd_mul_left d)
    · refine ⟨1,x,by simp,?_,fun p hp hl hd => e ⟨p,hp,hl,hd⟩⟩
      intro p hp hd
      have := Nat.dvd_one.mp hd
      have := hp.1
      omega

noncomputable def component (t x : Nat) : Nat :=
  if h : 0<x then Classical.choose (components t x h) else 0

private theorem spec {t x : Nat} (hx : 0<x) :
    ∃ u, x=component t x*u ∧ Smooth t (component t x) ∧ Rough t u := by
  unfold component
  rw [dif_pos hx]
  exact Classical.choose_spec (components t x hx)

theorem greatest_smooth {t x : Nat} (hx : 0<x) :
    Largest t x (component t x) := by
  obtain ⟨u,e,hs,hu⟩ := spec (t:=t) hx
  exact extract hx e hs hu

theorem match_iff {t x y : Nat} (ht : 2<t) (hx : 0<x) (hxy : x<y) (hy : y<x+t) :
    Match t x y ↔ component t x=component t y := by
  constructor
  · rintro ⟨s,u,v,hs,hu,hv,ru,rv⟩
    have b := small ht ru rv (by omega : s*u<s*v)
    have sm : Smooth t s := fun p _ hd => by have := Nat.le_of_dvd hs hd; omega
    have uniq {a b d : Nat} (ha : Largest t d a) (hb : Largest t d b) : a=b :=
      Nat.dvd_antisymm (hb.2.2 _ ha.1 ha.2.1) (ha.2.2 _ hb.1 hb.2.1)
    exact (uniq (greatest_smooth hx) (extract hx hu sm ru)).trans
      (uniq (extract (by omega) hv sm rv) (greatest_smooth (by omega)))
  · intro e
    obtain ⟨u,hu,_,ru⟩ := spec (t:=t) hx
    obtain ⟨v,hv,_,rv⟩ := spec (t:=t) (show 0<y by omega)
    have h : 0<component t x := by
      by_cases a : component t x=0
      · rw [a,Nat.zero_mul] at hu; omega
      omega
    rw [← e] at hv
    exact ⟨_,u,v,h,hu,hv,ru,rv⟩

noncomputable def distinctCount (t x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => by
    classical
    exact distinctCount t x k +
      if ∃ i, i<k ∧ component t (x+i)=component t (x+k) then 0 else 1

def CensusPeriod (t N : Nat) := ∀ n, distinctCount t (n+1) t=distinctCount t (n+N+1) t

theorem count_eq {t x k : Nat} (ht : 2<t) (hx : 0<x) (hk : k≤t) :
    distinctCount t x k=tally t x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : Repeat t x k ↔ ∃ i, i<k ∧ component t (x+i)=component t (x+k) := by
      apply exists_congr
      intro i
      apply and_congr_right
      intro hi
      exact match_iff ht (by omega) (by omega) (by omega)
    rw [distinctCount,tally,ih (by omega)]
    split <;> split
    · rfl
    · exact absurd (h.mpr (by assumption)) (by assumption)
    · exact absurd (h.mp (by assumption)) (by assumption)
    · rfl

theorem census_iff {t N : Nat} (ht : 2<t) : CensusPeriod t N ↔ Divisors t N := by
  rw [← count_iff ht]
  constructor
  · intro p x hx
    have h := p (x-1)
    rw [show x-1+1=x by omega,show x-1+N+1=x+N by omega,
        count_eq ht hx (by omega),count_eq ht (by omega) (by omega)] at h
    exact h
  · intro p n
    rw [count_eq ht (by omega) (by omega),count_eq ht (by omega) (by omega),
        show n+N+1=n+1+N by omega]
    exact p _ (by omega)

theorem census_thirteen (N : Nat) : CensusPeriod 13 N ↔ 138600 ∣ N := by
  rw [census_iff (by decide),← period_iff (by decide),thirteen]

#print axioms greatest_smooth
#print axioms match_iff
#print axioms count_eq
#print axioms census_iff
#print axioms census_thirteen
end Collision461
