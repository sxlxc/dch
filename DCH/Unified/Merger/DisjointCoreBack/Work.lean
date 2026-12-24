module
public import DCH.Unified.Merger.DisjointCoreBack.Certificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow Queue GuardWindowBridge Schedule
open TieBookWrapper (delivered delivered_size)

variable {p : Plan} {qs : List Ticket} {rs : List SearchResult} {H : Heap}
  {I J : Inputs} {L : List Point} {q : Point}

def backRate := queueRate + renewalRate + 1200
def Plan.units (p : Plan) (qs : List Ticket) (rs : List SearchResult) :=
  (departures qs rs).length + renewalSize p.left + renewalSize p.right + p.count

theorem Joined.drain (a : Joined p qs rs H) :
    ∃ g, Rerouted p.events p.frame g qs rs ∧ p.jobs.length = p.events.length := by
  obtain ⟨_,_,_,⟨_,_,⟨_,_,d,b,_⟩,_⟩,_⟩ := a.rows
  have len {x f zs ps} (w : BoundJobs x f zs ps) : zs.length = ps.length := by
    induction zs generalizing ps with
    | nil => cases ps <;> first | contradiction | rfl
    | cons z zs ih =>
      cases ps with
      | nil => contradiction
      | cons y ys => exact congrArg Nat.succ (ih w.2)
  have n := len b
  rw [List.length_zip,← d.hits.length_eq,min_self] at n
  exact ⟨_,d,n.trans d.len⟩

private theorem price {m k d a b c rep out z y u v : ℕ}
    (le : m ≤ 2*k+12) (report : out ≤ 1+rep)
    (q : z ≤ u*(1+k+d)) (cut : y ≤ v*(2+a+b)) :
    z+69*m+2+1+y+1+(173*c+51)+1+(22*m+39*out+29)+4 ≤
      (u+v+1200)*(2*(1+k+rep)+(d+a+b+c)) := by
  let n := 2*(1+k+rep)+(d+a+b+c)
  have ql := q.trans (Nat.mul_le_mul_left u (show 1+k+d ≤ n by unfold n;omega))
  have cl := cut.trans (Nat.mul_le_mul_left v (show 2+a+b ≤ n by unfold n;omega))
  change _ ≤ (u+v+1200)*n
  rw [Nat.add_mul,Nat.add_mul]
  unfold n at *
  omega

theorem Joined.work (a : Joined p qs rs H) (q : Point) (I J : Inputs)
    (le : p.events.length ≤ 2*L.length+12) :
    p.work rs (delivered I J q).length ≤
      backRate * (2*(1+L.length+(I.report J).length) + p.units qs rs) := by
  obtain ⟨_,drain,len⟩ := a.drain
  rw [Plan.work,len,Plan.clock]
  exact price le (delivered_size I J q) (drain.work le) (renewalWork p.left p.right)

end DCH.Unified.Merger.DisjointCoreBack
