import Unlabelled
/- Literal binomial block and exact least period, including every tail. -/
namespace Deficit1063
open Layers Exempt1063 Ratio389
set_option maxHeartbeats 2200000

def lcmTo : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (lcmTo n) (n+1)

theorem lcm_pos (n : Nat) : 0<lcmTo n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [lcmTo];exact Nat.lcm_pos ih (by omega)

theorem lcm_spec (K S : Nat) : lcmTo K ∣ S ↔ Common K S := by
  induction K with
  | zero => exact ⟨fun _ i hi hl => by omega,fun _ => Nat.one_dvd _⟩
  | succ n ih =>
    rw [lcmTo]
    constructor
    · intro d i hi le
      by_cases e : i=n+1
      · rw [e];exact Nat.dvd_trans (Nat.dvd_lcm_right _ _) d
      exact ih.mp (Nat.dvd_trans (Nat.dvd_lcm_left _ _) d) i hi (by omega)
    · intro h
      exact Nat.lcm_dvd (ih.mpr (fun i hi hl => h i hi (by omega))) (h _ (by omega) (by omega))

def modulus (K : Nat) := lcmTo K * lcmTo (K/2)

theorem modulus_pos (K : Nat) : 0<modulus K := Nat.mul_pos (lcm_pos _) (lcm_pos _)

theorem product_iff {K S : Nat} (hk : 2≤K) : Products K S ↔ modulus K ∣ S := by
  have lc (n : Nat) := (lcm_spec n _).mp (Nat.dvd_refl (lcmTo n))
  constructor
  · intro h
    have div : lcmTo K ∣ S := (lcm_spec K S).mpr (fun i hi le => by
      have := h i 1 hi le (by decide) (by omega)
      rw [Nat.mul_one] at this
      exact this)
    apply (Nat.dvd_div_iff_mul_dvd div).mp
    apply (lcm_spec _ _).mpr
    intro d hd le
    apply (Nat.dvd_div_iff_mul_dvd div).mpr
    have dd := h 1 d (by decide) (by omega) hd (by omega)
    rw [Nat.one_mul] at dd
    rw [Nat.mul_comm]
    apply (Nat.dvd_div_iff_mul_dvd dd).mp
    apply (lcm_spec _ _).mpr
    intro i hi hl
    apply (Nat.dvd_div_iff_mul_dvd dd).mpr
    rw [Nat.mul_comm]
    exact h i d hi hl hd (by omega)
  · intro h i d hi hl hd he
    exact Nat.dvd_trans (Nat.mul_dvd_mul (lc _ i hi hl) (lc _ d hd (by omega))) h

def choose (n K : Nat) := prodRange (n-K+1) K / fac K

private theorem fact_product {a K : Nat} (ha : 0<a) : fac K ∣ prodRange a K := by
  rw [fac_eq]
  apply dvd_all (pos (by decide) K) (pos ha K)
  intro p hp
  let b := a+K
  rw [product_layers hp (by decide : 0<1) K b (fun i hi => by
      have := Reduced677.depth hp (by omega : 0<1+i);unfold b;omega),
    product_layers hp ha K b (fun i hi => by
      have := Reduced677.depth hp (by omega : 0<a+i);unfold b;omega)]
  have aux (r : Nat) :
      sumTo (fun u => hits (p^u) 1 K) r ≤ sumTo (fun u => hits (p^u) a K) r := by
    induction r with
    | zero => exact Nat.le_refl _
    | succ r ih =>
      rw [sumTo,sumTo]
      apply Nat.add_le_add ih
      have hq := high hp (show 0<r+1 by omega)
      have f := floor_count hq 0 K
      simp only [Nat.zero_add,Nat.zero_div,Nat.add_zero] at f
      rw [f]
      have e := formula hq (a-1) K
      rw [show a-1+1=a by omega] at e
      omega
  exact aux b

theorem choose_eq {n K : Nat} (h : K≤n) :
    prodRange (n-K+1) K=fac K*choose n K :=
  (Nat.mul_div_cancel' (fact_product (by omega : 0<n-K+1))).symm

/-- Exactly one entry among n, n-1, ..., n-K+1 fails. -/
def Qualifies (n K : Nat) := ∃ e, e<K ∧ ¬ n-e ∣ choose n K ∧
  ∀ i, i<K → i≠e → n-i ∣ choose n K

theorem actual {n k : Nat} (hk : 0<k) (hn : k+1≤n) :
    Qualifies n (k+1) ↔ AnyGood (n-(k+1)+1) k := by
  let a := n-(k+1)+1
  have ha : 0<a := by unfold a;omega
  have eq (i : Nat) (hi : i≤k) : a+(k-i)=n-i := by unfold a;omega
  have hc : prodRange a (k+1)=fac (k+1)*choose n (k+1) := choose_eq hn
  constructor
  · rintro ⟨e,he,_,h⟩
    refine ⟨k-e,by omega,(witness_iff ha (by omega : k-e≤k) hc).mp ⟨ha,by omega,hc,?_⟩⟩
    intro i hi g
    rw [show a+i=n-(k-i) by unfold a;omega]
    exact h (k-i) (by omega) (by omega)
  · rintro ⟨j,hj,g⟩
    have w := (witness_iff ha hj hc).mpr g
    refine ⟨k-j,by omega,?_,?_⟩
    · rw [show n-(k-j)=a+j by unfold a;omega]
      intro d
      have f := lock w (Nat.dvd_refl _) d
      have := Nat.le_of_dvd (by omega) f
      have := Nat.mul_le_mul_right (a+j) (show 2≤k+1 by omega)
      omega
    · intro i hi g'
      rw [← eq i (by omega)]
      exact w.2.2.2 _ (by omega) (by omega)

def Tail (K B S : Nat) := ∀ n, K≤n → B≤n → (Qualifies n K ↔ Qualifies (n+S) K)

theorem periodic {k S : Nat} (hk : 1<k) (hs : 0<S) (h : modulus (k+1) ∣ S) :
    AnyPeriod k S := (any_iff_products hk hs).mpr ((product_iff (by omega)).mpr h)

theorem tail_iff {k S B : Nat} (hk : 1<k) (hs : 0<S) :
    Tail (k+1) B S ↔ modulus (k+1) ∣ S := by
  constructor
  · intro h
    apply (product_iff (by omega)).mp
    apply (any_iff_products hk hs).mp
    intro a ha
    let R := (B+1)*modulus (k+1)
    have hR : B<R := by
      have := Nat.mul_le_mul_left (B+1) (modulus_pos (k+1))
      unfold R;omega
    have rep := periodic hk (by omega : 0<R) (Nat.dvd_mul_left _ _)
    have g := h (a+R+k) (by omega) (by omega)
    rw [actual (by omega) (by omega),actual (by omega) (by omega),
      show a+R+k-(k+1)+1=a+R by omega,
      show a+R+k+S-(k+1)+1=a+S+R by omega] at g
    exact (rep a ha).trans (g.trans (rep (a+S) (by omega)).symm)
  · intro h n hn _
    rw [actual (by omega) hn,actual (by omega) (by omega),
        show n+S-(k+1)+1=n-(k+1)+1+S by omega]
    exact periodic hk hs h _ (by omega)

theorem exact_period {K S B : Nat} (hk : 3≤K) (hs : 0<S) :
    Tail K B S ↔ lcmTo K * lcmTo (K/2) ∣ S := by
  cases K with
  | zero => omega
  | succ k => exact tail_iff (by omega) hs

theorem least {K : Nat} (hk : 3≤K) :
    Tail K (2*K) (modulus K) ∧
    ∀ S, 0<S → Tail K (2*K) S → modulus K≤S := by
  exact ⟨(exact_period hk (modulus_pos K)).mpr (Nat.dvd_refl _),
    fun S hs h => Nat.le_of_dvd hs ((exact_period hk hs).mp h)⟩

#print axioms choose_eq
#print axioms actual
#print axioms exact_period
#print axioms least
end Deficit1063
