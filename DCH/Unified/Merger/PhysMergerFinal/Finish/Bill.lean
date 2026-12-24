module
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack
import all DCH.Unified.Merger.DisjointCoreBack.Payment
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Rebuilt
import Mathlib.Tactic

/-! Pay the wire and renewal preparation work from the existing bound on
the join. The fixed register load is independent of the size of the edit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open MergerCharges MergerReplace

def prep (p : Plan) := 88*p.events.length + 32*(p.left.w.size+p.right.w.size) +
  5*(p.left.old.length+p.right.old.length)

def overhead := 179 + BackPrep.loadBackBanksCost

private theorem total {m k d a b c rep out z y u v : ℕ}
    (le : m ≤ 2*k+12) (report : out ≤ 1+rep)
    (q : z ≤ u*(1+k+d)) (cut : y ≤ v*(2+a+b)) :
    z+69*m+2+1+y+1+(173*c+51)+1+(22*m+39*out+29)+4 + (88*m+32*(a+b)) ≤
      (u+v+1200)*(2*(1+k+rep)+(d+a+b+c)) := by
  let n := 2*(1+k+rep)+(d+a+b+c)
  have ql := q.trans (Nat.mul_le_mul_left u (show 1+k+d ≤ n by unfold n;omega))
  have cl := cut.trans (Nat.mul_le_mul_left v (show 2+a+b ≤ n by unfold n;omega))
  change _ ≤ (u+v+1200)*n
  rw [Nat.add_mul,Nat.add_mul]
  unfold n at *
  omega

variable {p : Plan} {I J : Inputs} {q : Point} {side flip : Bool}
  {K G : Finset Point} {L : List Point} {x y : Data} {workFront workTP : ℕ}
  {qs rs}

theorem joined_work (a : Rebuilt p qs rs) (q : Point) (I J : Inputs)
    (le : p.events.length ≤ 2*L.length+12) :
    p.work rs (delivered I J q).length + prep p ≤
      backRate * (2*units I J L + p.units qs rs) := by
  obtain ⟨_,drain,len⟩ := a.drain
  rw [Plan.work,len,Plan.clock]
  have pad : prep p ≤ 88*p.events.length+32*(renewalSize p.left+renewalSize p.right) := by
    unfold prep renewalSize
    omega
  exact (Nat.add_le_add_left pad _).trans (total le (TieBookWrapper.delivered_size I J q)
    (drain.work le) (renewalWork p.left p.right))

theorem paid (e : PerturbedEdit I K side q L J G flip) (a : Rebuilt p qs rs)
    (le : p.events.length ≤ 2*L.length+12)
    (f : Fees I J L x y workFront workTP (p.units qs rs)) :
    workFront+workTP+(p.work rs (delivered I J q).length+prep p) + charge J y ≤
      charge I x + C_back*(units I J L) := by
  obtain ⟨edit,rfl⟩ := ordinaryEdit e
  exact DisjointCoreBack.settle edit f.keep f.left.charges f.right.charges f.trace f.fee f.calls
    f.other f.cover f.packet f.room (joined_work a q I _ le)

end DCH.Unified.Merger.PhysMergerFinal.Finish
