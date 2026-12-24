module

public import DCH.Merger.Machine.BridgeFiniteSupportSplice
public import DCH.Merger.Machine.BridgeFiniteArchiveAnchors
public import DCH.Merger.Machine.BridgeFiniteRestoreFields

/-! Strict crossing edges have a unique pair of oriented shell pointers.
This identifies the single fixed-side neighbour read and the variable
edited-side walk with the same geometric ticket. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference
open scoped Classical

def low (p : Proposal) (d : Bool) := if d then p.c else p.a
def high (p : Proposal) (d : Bool) := if d then p.d else p.b
def near (p : Proposal) (d f : Bool) := if f then low p d else high p d
def far (p : Proposal) (d f : Bool) := if f then high p d else low p d

structure CrossingCut (g : Bool) (xs : List Cell) (x : ℝ) (a b : Cell) : Prop where
  cut : ∃pre post,oriented g xs=pre++a::b::post
  lower : before g x a
  upper : before (!g) x b

theorem CrossingCut.linked {s : Mem} {r xs g x a b} (c : CrossingCut g xs x a b) (thread : Thread s.heap r xs) :
    read s.heap a.addr (link g)=some (.ptr b.addr) := by
  obtain ⟨pre,post,h⟩ := c.cut
  have links := (oriented_rows thread g).1
  rw [h,List.map_append,links_append] at links
  exact links.2.1

theorem CrossingCut.unique {xs g x a b c e} (lhs : CrossingCut g xs x a b) (rhs : CrossingCut g xs x c e)
    (ord : (oriented g xs).Pairwise fun u v => axis g u.point<axis g v.point) : a=c ∧ b=e := by
  obtain ⟨ap,as,A⟩ := lhs.cut
  obtain ⟨bp,bs,B⟩ := rhs.cut
  let key (c : Cell) := axis g c.point
  let col := if g then x else -x
  have low_ (c : Cell) (l : before g x c) : key c<col := by cases g <;> simpa [key,col,before,axis] using l
  have high_ (c : Cell) (h : before (!g) x c) : col<key c := by cases g <;> simpa [key,col,before,axis] using h
  have ac := low_parts key col a b ap as (A ▸ ord) (low_ _ lhs.lower) (high_ _ lhs.upper)
  have bc := low_parts key col c e bp bs (B ▸ ord) (low_ _ rhs.lower) (high_ _ rhs.upper)
  have left : ap++[a]=bp++[c] := ac.symm.trans (by rw [←A,B];exact bc)
  have right : b::as=e::bs := by
    apply List.append_cancel_left (as:=ap++[a])
    calc
      _=ap++a::b::as := by simp
      _=bp++c::e::bs := A.symm.trans B
      _=(ap++[a])++e::bs := by rw [left];simp
  exact ⟨by simpa using congrArg List.getLast? left,(List.cons.inj right).1⟩

theorem target_cuts {xs : Bool→List Cell} {q : FiniteQueue.Ticket} (source : Sweep.SourcePair (xs false) (xs true) q.proposal)
    (meet : q.proposal.edges.Meets q.x) (d f : Bool) : CrossingCut f (xs d) q.x (near q.proposal d f) (far q.proposal d f) := by
  have edge : Sweep.SourceEdge (xs d) (low q.proposal d) (high q.proposal d) := by cases d;exact source.left;exact source.right
  have range : (low q.proposal d).point.1<q.x ∧ q.x<(high q.proposal d).point.1 := by cases d;exact meet.1.1;exact meet.1.2
  obtain ⟨pre,post,cut,to_⟩ := edge
  cases post with
  | nil =>
    have eq : low q.proposal d=high q.proposal d := to_
    exact ((congrArg (fun c : Cell => c.point.1) eq) ▸ range.1).asymm range.2 |>.elim
  | cons h rest =>
    change h=high q.proposal d at to_
    subst h
    cases f
    · exact ⟨⟨rest.reverse,pre.reverse,by simp [oriented,near,far,cut,List.append_assoc]⟩,range.2,range.1⟩
    · exact ⟨⟨pre,rest,cut⟩,range.1,range.2⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
