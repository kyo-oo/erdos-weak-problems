/- Exhaustive arithmetic progression search in the modular formulation
of Erdos451. A forbidden prime divides the product iff (n-1)%p < k. -/
namespace Sieve451
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => f i && allB f i
theorem useB {f : Nat → Bool} {n : Nat} (h : allB f n=true)
    (i : Nat) (hi : i<n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allB,Bool.and_eq_true] at h
    by_cases e : i=n
    · subst i; exact h.1
    · exact ih h.2 (by omega)

def acceptable (k n : Nat) (ps : List Nat) :=
  ps.all (fun p => decide (k ≤ (n-1)%p))

def visit (k B : Nat) : List Nat → Nat → Nat → Bool
  | [],a,m => decide (B ≤ a ∨ (a ≤ 2*k ∧ B ≤ a+m))
  | p::ps,a,m =>
      if B ≤ a then true
      else if B ≤ m then decide (a ≤ 2*k) || !acceptable k a (p::ps)
      else allB (fun j =>
        let b := a+m*j
        if B ≤ b ∨ (b-1)%p < k then true else visit k B ps b (m*p)) p

theorem excludes {k B n : Nat} (hn : 2*k<n) (hb : n<B)
    (ps : List Nat) (hpos : ∀ p ∈ ps, 0<p)
    (ok : acceptable k n ps=true) (a m w : Nat) (e : n=a+m*w) (ha : 0<a)
    (cert : visit k B ps a m=true) : False := by
  induction ps generalizing a m w with
  | nil =>
    rw [visit] at cert
    have ht := of_decide_eq_true cert
    cases w with
    | zero => simp at e; omega
    | succ w => rw [Nat.mul_succ] at e; omega
  | cons p ps ih =>
    have hp := hpos p (by simp)
    have ht := Nat.zero_le (m*w)
    rw [visit,if_neg (by omega)] at cert
    split at cert
    · cases w with
      | zero =>
        simp at e
        subst n
        rw [ok] at cert
        simp at cert
        omega
      | succ w => rw [Nat.mul_succ] at e; omega
    · have c := useB cert (w%p) (Nat.mod_lt w hp)
      let b := a+m*(w%p)
      have he : n=b+m*p*(w/p) := by
        unfold b
        rw [Nat.add_assoc,Nat.mul_assoc m p,← Nat.mul_add,Nat.mod_add_div,e]
      have hl : 0<b := by unfold b; omega
      have hm : (n-1)%p=(b-1)%p := by
        rw [show n-1=(b-1)+p*(m*(w/p)) by rw [Nat.mul_left_comm p m,← Nat.mul_assoc m p]; omega,
          Nat.add_mul_mod_self_left]
      unfold acceptable at ok
      rw [List.all_cons,Bool.and_eq_true] at ok
      have hh := of_decide_eq_true ok.1
      rw [hm] at hh
      change (if B ≤ b ∨ (b-1)%p < k then true else visit k B ps b (m*p))=true at c
      rw [if_neg (by omega)] at c
      exact ih (fun q hq => hpos q (by simp [hq])) ok.2 b (m*p) (w/p) he hl c

def prime (p : Nat) : Bool :=
  decide (2 ≤ p) && allB (fun i => decide ((i+2)^2>p ∨ p%(i+2)≠0)) p

def primes (k : Nat) := (List.range (2*k)).filter (fun p => decide (k<p) && prime p)

def Minimum (k N : Nat) : Prop :=
  2*k<N ∧ acceptable k N (primes k)=true ∧
    ∀ n, 2*k<n → acceptable k n (primes k)=true → N≤n

theorem fromSearch {k N : Nat} {ps : List Nat} (e : primes k=ps)
    (hw : 2*k<N) (ok : acceptable k N ps=true)
    (cert : visit k N ps (2*k+1) 1=true) : Minimum k N := by
  unfold Minimum
  rw [e]
  refine ⟨hw,ok,?_⟩
  intro n h hn
  by_cases he : n<N
  · have hp : ∀ p ∈ ps, 0<p := by
      intro p hh
      rw [← e,primes,List.mem_filter,Bool.and_eq_true] at hh
      have := of_decide_eq_true hh.2.1
      omega
    exact (excludes h he ps hp hn (2*k+1) 1 (n-(2*k+1)) (by omega) (by omega) cert).elim
  · omega

theorem exact40 : Minimum 40 1702197 := by
  apply fromSearch (ps := [41,43,47,53,59,61,67,71,73,79]) (by decide +kernel) (by decide) (by decide +kernel)
  decide +kernel
#print axioms exact40

end Sieve451
