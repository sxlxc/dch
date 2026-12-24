module

public import DCH.Parametric.ForcedHistory
public import DCH.Parametric.EpochSummary
public import DCH.Bootstrap

/-! Substitute the paper's barrier count in the charges for a mixed
epoch. Only deletions pay the squared secondary-deletion function. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance IntervalTree.BucketMemory
open scoped Classical

def barrierCount (j f : ℕ) := min (rankBudget j) (j/(f+1))

theorem forced_price {j : ℕ} (big : 256≤j) (n d f k : ℕ)
    (charged : k≤2*n*barrierCount j f+2*(rankBudget j/(barrierCount j f+1)+1)*d+2*d) :
    (d+k)*(f+1)≤2*n*j+24*d*(f^2+j) := by
  let h := rankBudget j
  let F := f+1
  let b := barrierCount j f
  let stride := h/(b+1)+1
  have bound : h≤j := (epoch_parameters big).2.2.2.1
  obtain ⟨insertion,deletion⟩ := barrier_budget h j F bound (Nat.zero_lt_succ _)
  change b*F≤j at insertion
  change F*(1+h/(b+1))≤2*(F^2+j) at deletion
  rw [Nat.add_comm 1] at deletion
  have del' : stride*F≤2*(F^2+j) := (Nat.mul_comm ..).le.trans deletion
  have old : k≤2*n*b+2*stride*d+2*d := charged
  have mul := Nat.mul_le_mul_right F (Nat.add_le_add_left old d)
  have ins := Nat.mul_le_mul_left (2*n) insertion
  have del := Nat.mul_le_mul_left (2*d) del'
  have large : 3*F+4*(F^2+j)≤24*(f^2+j) := by
    dsimp [F]
    have norm : f≤f^2 := by cases f with | zero => rfl | succ f => nlinarith
    nlinarith
  have spare := Nat.mul_le_mul_left d large
  change (d+k)*F≤_
  nlinarith only [mul,ins,del,spare]

theorem secondary_bill {V E j} (hp : VerticalHeap V E) (tag : Point→ℕ) (big : 256≤j)
    (cs : List SecondaryCall) (n d failed : ℕ) (small : d≤n)
    (issues : (cs.map SecondaryCall.chunks).sum≤7*(n+d))
    (entries : (cs.map (SecondaryCall.volume tag)).sum≤56*n*rankBudget j)
    (edits : (cs.map SecondaryCall.erased).sum=d)
    (failures : failed≤2*n*barrierCount j (E (j^4))+2*(rankBudget j/(barrierCount j (E (j^4))+1)+1)*d+2*d) :
    SecondaryCall.bill hp tag j cs failed ≤ 2000000*(hp.factor+1)*(n*j+d*(E (j^4))^2)+6*cs.length := by
  let c := hp.factor
  let f := E (j^4)
  let lines := (cs.map (SecondaryCall.volume tag)).sum
  let born := (cs.map SecondaryCall.chunks).sum
  let h := rankBudget j
  let K := rate hp (2*j^4)
  have growth := Nat.mul_le_mul_right (20*j+9) issues
  have chg (i : ℕ) : i*(20*j+9) ≤ i*(29*j) := Nat.mul_le_mul_left _ (by omega)
  have chunks : born*(20*j+9)≤406*n*j := by
    have z := Nat.mul_le_mul_right (29*j) (show 7*(n+d)≤14*n by omega)
    exact (growth.trans ((chg (7*(n+d))).trans z)).trans_eq (by ring)
  have unit := split_rate big hp
  change h*(3*K+56)≤(800*c+4000)*j at unit
  have total := Nat.mul_le_mul_right (6*K+60) entries
  have bulk := Nat.mul_le_mul_left (112*n) unit
  have line : lines*(6*K+60)≤112*(800*c+4000)*n*j := by
    change lines*(6*K+60)≤56*n*h*(6*K+60) at total
    nlinarith only [total,bulk,Nat.zero_le (h*n)]
  have logs := (epoch_logs (n:=0) big (Nat.zero_le _)).2.2.2
  have smallLog : degreeLog j≤j := (Nat.sub_le ..).trans (Nat.log_le_self ..)
  have access := Nat.mul_le_mul_left (6*c+32) (logs.trans (Nat.mul_le_mul_left 9 smallLog))
  have erasePrice : 48+(6*c+32)*logBudget (j^4) ≤ (54*c+336)*j := by nlinarith only [access,big]
  have deletions := Nat.mul_le_mul small erasePrice
  have pay := Nat.mul_le_mul_left c (forced_price big n d f failed failures)
  have fewer := Nat.mul_le_mul_right j small
  have paid := Nat.mul_le_mul_left (24*c) fewer
  unfold SecondaryCall.bill;rw [edits]
  change born*(20*j+9)+lines*(6*K+60)+6*cs.length+d*(48+(6*c+32)*logBudget (j^4))+(d+failed)*(c*(f+1))≤_
  change _≤2000000*(c+1)*(n*j+d*f^2)+6*cs.length
  nlinarith only [chunks,line,deletions,pay,paid,Nat.zero_le (c*n*j),Nat.zero_le (c*d*f^2),Nat.zero_le (n*j),Nat.zero_le (d*f^2)]

end DCH.Parametric.Outer.Catalog
