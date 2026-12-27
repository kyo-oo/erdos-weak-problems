import Deficit
namespace Deficit1063
open Ratio389 Exempt1063 Layers
set_option maxHeartbeats 1800000

def distance (i j : Nat) := (i-j)+(j-i)

theorem dist_dvd {a i j q : Nat} (d : q ∣ a+j) :
    q ∣ distance i j ↔ q ∣ a+i := by
  unfold distance
  by_cases e : j≤i
  · rw [show i-j+(j-i)=a+i-(a+j) by omega]
    exact ⟨fun u => by
      have h := Nat.dvd_add u d
      rw [show a+i-(a+j)+(a+j)=a+i by omega] at h;exact h,fun u => Nat.dvd_sub u d⟩
  · rw [show i-j+(j-i)=a+j-(a+i) by omega]
    exact ⟨fun u => by
      have h := Nat.dvd_sub d u
      rw [show a+j-(a+j-(a+i))=a+i by omega] at h;exact h,fun u => Nat.dvd_sub d u⟩

def Pass (p a k j : Nat) :=
  loss p a (k+1)=0 ∨ ∀ i, i≤k → i≠j →
    val p (distance i j)+loss p a (k+1)≤val p (a+j)

theorem local_iff {p a k j C : Nat} (hp : Prime p) (ha : 0<a)
    (hj : j≤k) (hc : prodRange a (k+1)=fac (k+1)*C) :
    (∀ i, i≤k → i≠j → val p (a+i)≤val p C) ↔ Pass p a k j := by
  obtain ⟨r,hr,h⟩ := maximum p a k
  have hb := balance hp ha hc hr h
  have hx : 0<a+j := by omega
  by_cases e : loss p a (k+1)=0
  · exact ⟨fun _ => .inl e,fun _ i hi _ => by have := h i hi; omega⟩
  have hd (i : Nat) (g : i≠j) : 0<distance i j := by unfold distance;omega
  constructor
  · intro all
    have er : r=j := by
      by_cases f : r=j
      · exact f
      have := all r hr f
      omega
    subst r
    right
    intro i hi g
    have h1 := all i hi g
    by_cases f : val p (distance i j)≤val p C
    · omega
    have d := (power (e:=val p C+1) hp hx).mpr (by omega)
    have v := (power hp (by omega : 0<a+i)).mp
      ((dist_dvd d).mp ((power hp (hd i g)).mpr (by omega)))
    omega
  · rintro (g|test)
    · contradiction
    have er : r=j := by
      by_cases f : r=j
      · exact f
      have t := test r hr f
      have d := (power hp hx).mpr (Nat.le_refl _)
      have v := (power hp (hd r f)).mp ((dist_dvd d).mpr
        ((power hp (by omega : 0<a+r)).mpr (h j hj)))
      omega
    subst r
    intro i hi g
    have t := test i hi g
    have d := (power hp hx).mpr (h i hi)
    have v := (power hp (hd i g)).mp ((dist_dvd d).mpr
      ((power hp (by omega : 0<a+i)).mpr (Nat.le_refl _)))
    omega

/-- Exact test using the prime powers through the block length and
the valuations of distances from the selected exception. -/
theorem witness_iff {a k j C : Nat} (ha : 0<a)
    (hj : j≤k) (hc : prodRange a (k+1)=fac (k+1)*C) :
    Witness a k j C ↔ ∀ p, Prime p → Pass p a k j := by
  have hpC := bin_pos ha hc
  constructor
  · intro h p hp
    exact (local_iff hp ha hj hc).mp
      (fun i hi g => mono hp (by omega) hpC (h.2.2.2 i hi g))
  · intro h
    exact ⟨ha,hj,hc,fun i hi g => dvd_all (by omega) hpC
      (fun p hp => (local_iff hp ha hj hc).mpr (h p hp) i hi g)⟩

#print axioms local_iff
#print axioms witness_iff
end Deficit1063
