module

public import DCH.Kinetic.Carry

/-! The cost of the actual balanced primary joins and the list operations
during base-g insertion, including the potential of consumed block stores. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

def joinUnit {K} (P : Primary K) (p : ℕ) := (p+3)*(P.factor+3)

theorem carry_cost {K} (P : Primary K) (p : ℕ) (x : K) (bs : Buckets K)
    (pos : 1 ≤ P.weight x) (stored : ∀ k ∈ bs.flatten, 1 ≤ P.weight k)
    (fit : ∀ b ∈ bs, b.length < 2^p) :
    let g := 2^p
    let r := carry P g x bs
    let m := pushMass g P.weight (fun xs => (group P xs).ret) x bs
    r.time+P.bank r.entry+joinUnit P p*P.weight x ≤
      P.bank x + massOf P.bank r.retired + joinUnit P p*m + g+2 := by
  let g := 2^p
  let W := joinUnit P p
  induction bs generalizing x with
  | nil => have h := Nat.zero_le (2^p); simp [carry,pushMass,massOf]; omega
  | cons b bs ih =>
    have hb : b.length < g := fit _ (by simp)
    by_cases small : b.length+1 < g
    · simp only [carry,pushMass,List.length_cons,show 2^p = g from rfl,small,ite_true]
      simp [massOf]; omega
    · have full : (x::b).length = g := by simp; omega
      let k := (group P (x::b)).ret
      have wk : P.weight k = P.weight x + massOf P.weight b := group_weight P _
      have length : g ≤ P.weight k := by
        rw [←full,group_weight]
        simpa [Nat.add_comm] using List.sum_le_sum (l := x::b) (f := fun _ => 1) (g := P.weight) (by
          intro a h
          rcases List.mem_cons.mp h with rfl|h
          · exact pos
          · exact stored a (List.mem_flatten.mpr ⟨b,by simp,h⟩))
      have iw := ih k (by omega) (fun a h => stored a (by simp [h])) (fun a h => fit a (by simp [h]))
      have charge := group_budget P (x::b)
      have clog : Nat.clog 2 (x::b).length = p := by rw [full]; exact Nat.clog_pow 2 p (by decide)
      rw [clog] at charge
      change (group P (x::b)).time + P.bank k ≤
        P.bank x + massOf P.bank b + p*(P.factor*(P.weight x+massOf P.weight b)+(x::b).length)+1 at charge
      rw [←wk,full] at charge
      have overhead : p*(P.factor*P.weight k+g)+1+2*b.length+2 ≤ W*P.weight k := by
        have hm := Nat.mul_le_mul_left p length
        dsimp [W,joinUnit]; nlinarith
      let r := carry P g k bs
      let m := pushMass g P.weight (fun xs => (group P xs).ret) k bs
      change r.time+P.bank r.entry+W*P.weight k ≤ P.bank k+massOf P.bank r.retired+W*m+g+2 at iw
      simp only [carry,pushMass,List.length_cons,show 2^p = g from rfl,small,ite_false]
      change (group P (x::b)).time+r.time+2*b.length+2+P.bank r.entry+W*P.weight x ≤
        P.bank x + massOf P.bank (b++r.retired)+W*(P.weight x+m)+g+2
      have hbma : massOf P.bank (b++r.retired) = massOf P.bank b+massOf P.bank r.retired := by simp [massOf]
      rw [hbma,Nat.mul_add]
      omega

theorem carry_coverage {K} (P : Primary K) (g : ℕ) (x : K) (bs : Buckets K) :
    P.weight (carry P g x bs).entry ≤ pushMass g P.weight (fun xs => (group P xs).ret) x bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [carry,pushMass,List.length_cons]
    split
    · simp
    · exact (ih _).trans (Nat.le_add_left ..)

theorem insert_primary {K} (P : Primary K) (p : ℕ) (a : Point) (bs : Buckets K)
    (stored : ∀ k ∈ bs.flatten, 1 ≤ P.weight k) (fit : ∀ b ∈ bs, b.length < 2^p) (d extra : ℕ)
    (cap : (carry P (2^p) (P.singleton a).ret bs).buckets.length ≤ d+1) :
    let x := (P.singleton a).ret
    let r := carry P (2^p) x bs
    let U := joinUnit P p+extra
    (P.singleton a).time+r.time+
      (mass P.bank r.buckets + U * reserve P.weight d r.buckets) + extra*P.weight r.entry ≤
      (mass P.bank bs + U * reserve P.weight d bs) + U*(d+1)+2^p+P.factor+2 := by
  let x := (P.singleton a).ret
  let g := 2^p
  let r := carry P g x bs
  let join := fun xs => (group P xs).ret
  let m := pushMass g P.weight join x bs
  let W := joinUnit P p
  have wx : P.weight x = 1 := P.leaf_weight a
  have leaf := P.leaf_cost a
  have cc := carry_cost P p x bs wx.ge stored fit
  change r.time+P.bank r.entry+W*P.weight x ≤ P.bank x+massOf P.bank r.retired+W*m+g+2 at cc
  have shape : r.buckets = push g join x bs := carry_buckets P g x bs
  have total := push_credit g P.weight join (group_weight P) d x bs (shape ▸ cap)
  rw [←shape,wx,Nat.mul_one] at total
  change m + reserve P.weight d r.buckets = _ at total
  have left := carry_coverage P g x bs
  change P.weight r.entry ≤ m at left
  have coverage := Nat.mul_le_mul_left extra left
  obtain ⟨after,prior,final⟩ := carry_partition P g x bs
  change bs.flatten = r.retired++after at prior
  change r.buckets.flatten = r.entry::after at final
  have b₁ : mass P.bank bs = massOf P.bank r.retired + massOf P.bank after := by
    simp [mass,prior,massOf]
  have b₂ : mass P.bank r.buckets = P.bank r.entry + massOf P.bank after := by
    simp [mass,final,massOf]
  change (P.singleton a).time+r.time + (mass P.bank r.buckets +(W+extra)*reserve P.weight d r.buckets)
    + extra*P.weight r.entry ≤ (mass P.bank bs + (W+extra)*reserve P.weight d bs)+(W+extra)*(d+1)+g+P.factor+2
  rw [b₁,b₂]
  change (P.singleton a).time + P.bank x ≤ P.factor at leaf
  have mulBank := congrArg ((W+extra)*·) total
  simp only [Nat.mul_add,Nat.add_mul] at mulBank
  simp only [Nat.mul_add,Nat.add_mul]
  omega

end DCH.Kinetic
