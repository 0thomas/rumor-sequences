import Prime

/-!
Characterization by the next multiple. If d is the least nontrivial
divisor of b and d < b, a whole class of endpoints is absent at
every row S divisible by d*b^d, from launches at S-d-1.
-/
namespace Rumor.Cuts
open OMA.S_oeis_a177356 Rumor.Boundary Rumor.Translate
variable {b n h q d u v x : Nat}

theorem straight (hb : 1 < b) (hx : 0 < x) (ht : b^h*x < n+h) :
    rumorSeq b n x h = b^h*x ∧ x < n := by
  induction h with
  | zero =>
    simp [rumorSeq] at *
    omega
  | succ h ih =>
    rw [pow_mul] at ht
    have hu := Nat.mul_le_mul_right (b^h*x) (show 2 ≤ b by omega)
    have hv := Nat.mul_pos (Nat.one_le_pow h b (by omega)) hx
    obtain ⟨he,hle⟩ := ih (by omega)
    rw [rumorSeq,he,show h+1+n=n+(h+1) by omega,Nat.mod_eq_of_lt ht,pow_mul]
    exact ⟨rfl,hle⟩

def LeastDiv (b d : Nat) : Prop :=
  1<d ∧ d ∣ b ∧ ∀ k, 1<k → k ∣ b → d≤k

theorem least_exists (hd : 1<d) (hdv : d ∣ b) : ∃ c ≤ d, LeastDiv b c := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : ∃ c < d, 1<c ∧ c ∣ b
    · obtain ⟨c,hc,hc',hc''⟩ := h
      obtain ⟨k,hk,hk'⟩ := ih c hc hc' hc''
      exact ⟨k,by omega,hk'⟩
    refine ⟨d,Nat.le_refl _,hd,hdv,?_⟩
    intro k hk hk'
    apply Classical.byContradiction
    intro ht
    exact h ⟨k,by omega,hk,hk'⟩

/-- Write d=h+1. If S=b*q and q=b^h*(d*u), a state b^d*v at S
requires d to divide v. This holds even for unrestricted natural seeds. -/
theorem obstruction (hb : 1<b) (hd : LeastDiv b (h+1))
    (hs : n+1+(h+1)=b*q) (hq : q=b^h*((h+1)*u))
    (hv : 0<v) (z : Nat)
    (he : rumorSeq b n z (1+(h+1)) = b*(b^h*v)) : h+1 ∣ v := by
  obtain ⟨hd1,hdv,least⟩ := hd
  have hdS := Nat.dvd_trans hdv (Nat.dvd_mul_right b q)
  have hdn : h+1 ∣ n+1 := by
    rw [← hs] at hdS
    exact (Nat.dvd_add_left (Nat.dvd_refl _)).mp hdS
  have hg : ∀ j, 0<j → j≤h → Nat.Coprime (n+1+j) b := by
    intro j hj hj'
    unfold Nat.Coprime
    let g := Nat.gcd (n+1+j) b
    have hgb : g ∣ b := Nat.gcd_dvd_right _ _
    have hgj : g ∣ h+1-j := by
      have ht := Nat.dvd_sub (Nat.dvd_trans hgb (Nat.dvd_mul_right b q))
                             (Nat.gcd_dvd_left (n+1+j) b)
      rwa [← hs,show n+1+(h+1)-(n+1+j)=h+1-j by omega] at ht
    have hl := Nat.le_of_dvd (show 0<h+1-j by omega) hgj
    have hp : 0<g := Nat.pos_of_dvd_of_pos hgb (by omega)
    change g=1
    by_cases hgt : 1<g
    · have := least g hgt hgb
      omega
    · omega
  let a := rumorSeq b n z 1
  let y := rumorSeq b (n+1) a h
  have ha : a<n+1 := path (Or.inr (by omega))
  have hy : y<n+1+h := path (Or.inl ha)
  have hda : h+1 ∣ a := by
    unfold a
    rw [rumorSeq,show 0+1+n=n+1 by omega]
    exact (Nat.dvd_mod_iff hdn).mpr (Nat.dvd_trans hdv (Nat.dvd_mul_right _ _))
  have hmod : y%q=b^h*v := by
    rw [split_walk,rumorSeq,show h+1+(n+1)=b*q by omega,Nat.mul_mod_mul_left] at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<b) he
  let x := v+((h+1)*u)*(y/q)
  have hxy : b^h*x=y := by
    unfold x
    rw [Nat.mul_add,← Nat.mul_assoc,← hq,← hmod,Nat.mod_add_div]
  obtain ⟨hx,hxl⟩ := straight (h:=h) (n:=n+1) hb (by unfold x; omega : 0<x) (by rwa [hxy])
  have heq : a=x := injective hg (Nat.le_of_lt ha) (Nat.le_of_lt hxl) (by rw [hx,hxy])
  rw [heq] at hda
  exact (Nat.dvd_add_left (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))).mp hda

/-- Exact image inside the sublattice of multiples of b^d at S.
When v=d*w, the residue of q*w gives a concrete launch. -/
theorem class_iff (hb : 1<b) (hd : LeastDiv b (h+1))
    (hs : n+1+(h+1)=b*q) (hq : q=b^h*((h+1)*u))
    (hv : 0<v) (ht : b^(h+1)*v<b*q) :
    (∃ z≤n, rumorSeq b n z (1+(h+1))=b^(h+1)*v) ↔ h+1 ∣ v := by
  constructor
  · rintro ⟨z,_,he⟩
    rw [pow_mul] at he
    exact obstruction hb hd hs hq hv z he
  · intro hdiv
    obtain ⟨hw,hlt⟩ := straight (h:=h+1) (n:=n+1) hb hv (by rwa [hs])
    obtain ⟨w,he⟩ := hdiv
    have hseed : rumorSeq b n (q*w%(n+1)) 1 = v := by
      rw [rumorSeq,rumorSeq,show 0+1+n=n+1 by omega,Nat.mul_mod_mod,
        ← Nat.mul_assoc,← hs,Nat.add_mul,← he,Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlt]
    refine ⟨q*w%(n+1),Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)),?_⟩
    rwa [split_walk,hseed]

def ExactCuts (b : Nat) : Prop :=
  ∀ n k q : Nat, 0<n → k<b → n+(k+1)=b*q →
    ∀ r<q, ∃ z≤n, rumorSeq b n z (k+1)=b*r

theorem characterization (hb : 1<b) :
    ExactCuts b ↔ (∀ d : Nat, d ∣ b → d=1 ∨ d=b) := by
  constructor
  · intro hn d hd
    have hp := Nat.pos_of_dvd_of_pos hd (by omega : 0<b)
    have hl := Nat.le_of_dvd (by omega : 0<b) hd
    by_cases he : d=1 ∨ d=b
    · exact he
    obtain ⟨c,hc,hdiv⟩ := least_exists (by omega : 1<d) hd
    have hc1 := hdiv.1
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
    let q := b^h*((h+1)*1)
    have hv := Nat.one_le_pow h b (by omega)
    have hq : b^h<q := by
      unfold q
      rw [Nat.mul_one,Nat.mul_succ]
      have := Nat.mul_pos hv (show 0<h by omega)
      omega
    have hu := Nat.mul_le_mul_left b (by omega : 2≤q)
    let n := b*q-((h+1)+1)
    have hs : n+((h+1)+1)=b*q := by unfold n; omega
    obtain ⟨z,_,hz⟩ := hn n (h+1) q (by omega) (by omega) hs (b^h*1) (by omega)
    rw [show h+1+1=1+(h+1) by omega] at hz
    have ht := obstruction (v:=1) (u:=1) hb hdiv (by omega : n+1+(h+1)=b*q) rfl
      (by omega) z hz
    have := Nat.eq_one_of_dvd_one ht
    omega
  · intro hp n k q _ hk he r hr
    exact prime_cut hb hp hk he hr
end Rumor.Cuts
#print axioms Rumor.Cuts.obstruction
#print axioms Rumor.Cuts.class_iff
#print axioms Rumor.Cuts.characterization
