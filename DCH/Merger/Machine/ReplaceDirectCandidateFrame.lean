module

public import DCH.Merger.Machine.ReplaceDirectCandidateRead
public import DCH.Merger.Machine.ReplaceDirectPresented
import Mathlib.Tactic

/-! The local candidate packet is computed on the actual source splice.
The lists on either side of the packet describe the untouched frame
and are never passed to the procedure. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open BridgeCode.Capture Cslib.Algorithms.Lean CandidateWindow

variable {V T : Finset Point} {lo p hi : Point} {L : List Point}
namespace CandidateRead

/-- The old and new source frames share their exterior cells, including
their addresses. Their candidate tables share both exterior row lists.
The only new list in the statement is the packet returned by the read. -/
def Stored (old : CandidateTable V) (next : CandidateTable T)
    (before after_ : List Cell) (root : ℕ) (m : Mem) (lo p hi : Point) (L : List Point) : Prop :=
  ∃(pre tail fresh : List Cell) (a z b : Cell) (out : List CandidateWindow.Row),
    before=pre++[a,z,b]++tail ∧ after_=pre++(a::fresh)++b::tail ∧
    fresh.map Cell.point=L ∧ a.point=lo ∧ z.point=p ∧ b.point=hi ∧
    Thread m.heap root after_ ∧ m.reg 7=.ptr a.addr ∧ m.reg 8=.ptr b.addr ∧
    (issue m L).ret=some out ∧ (issue m L).time=22*L.length+56 ∧
    out.map CandidateWindow.Row.point=lo::L++[hi] ∧ out.length=L.length+2 ∧
    let left := pre.map Cell.point
    let right := tail.map Cell.point
    old.data.toList.map view=rows none (some lo) left++
      rows left.getLast? right.head? [lo,p,hi]++rows (some hi) none right ∧
    next.data.toList.map view=rows none (some lo) left++out++rows (some hi) none right

theorem execute (old : CandidateTable V) (next : CandidateTable T)
    {before after_ pre tail fresh : List Cell} {root : ℕ} {m : Mem} {a z b : Cell}
    (original : before.map Cell.point=UpperChain V)
    (updated : after_.map Cell.point=UpperChain T)
    (prev : before=pre++[a,z,b]++tail) (now : after_=pre++(a::fresh)++b::tail)
    (packet : fresh.map Cell.point=L) (first : a.point=lo) (pivot : z.point=p) (last : b.point=hi)
    (th : Thread m.heap root after_) (lp : m.reg 7=.ptr a.addr) (rp : m.reg 8=.ptr b.addr) :
    Stored old next before after_ root m lo p hi L := by
  have live := th
  rw [now] at live
  obtain ⟨output,cost⟩ := issue_eq (L:=L) live lp rp
  rw [first,last] at output
  refine ⟨pre,tail,fresh,a,z,b,_,prev,now,packet,first,pivot,last,th,lp,rp,output,cost,
    rows_points ..,?_,?_,?_⟩
  · have count := congrArg List.length
      (rows_points (pre.map Cell.point).getLast? (tail.map Cell.point).head? (lo::L++[hi]))
    simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at count
    omega
  · rw [canonical,←original,prev]
    simp only [List.map_append,List.map_cons,List.map_nil,first,pivot,last]
    exact window _ [p] _ lo hi
  · rw [canonical,←updated,now]
    simp only [List.map_append,List.map_cons,packet,first,last,List.append_assoc,List.cons_append]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      window (pre.map Cell.point) L (tail.map Cell.point) lo hi

end CandidateRead

variable {I : Inputs} {d : Bool} {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {handle : ℕ} {cells_ : StorageView} {guide : Stations.Guide}

theorem Open.candidate_rows (step : Open x handle lo hi reuse)
    (rep : Presented s u cells_ guide) :
    CandidateRead.Stored u.prevTab x.next (cells d s.A s.B) (x.post.chain d)
      (headers s.l s.r d) x.v lo p hi L := by
  obtain ⟨entry⟩ := step.entry
  have low : x.post.guards.before.getLast?.map Cell.point=some lo :=
    (x.post.neighbors false).trans step.region.left
  have high : x.post.guards.after_.head?.map Cell.point=some hi :=
    (x.post.neighbors true).trans step.region.right
  obtain ⟨a,la,pa⟩ := Option.map_eq_some_iff.mp low
  obtain ⟨b,lb,pb⟩ := Option.map_eq_some_iff.mp high
  obtain ⟨pre,cut⟩ := List.getLast?_eq_some_iff.mp la
  obtain ⟨tail,back⟩ := List.head?_eq_some_iff.mp lb
  refine CandidateRead.execute _ _ (pre:=pre) (tail:=tail) (SourceImage.points rep.bridge d)
    (entry.scene.points d) ?_ ?_ x.post.packetPoints pa x.post.guards.point pb (entry.scene.sources d) ?_ ?_
  · refine x.post.guards.source.trans ?_
    rw [cut,back,List.append_assoc,List.append_assoc]
    rfl
  · simp only [SplicePost.chain,patched,ite_true,cut,back,List.append_assoc,List.cons_append,
      List.nil_append]
  · rw [entry.ports 7 (by decide),x.post.ports.2.2.1,la]
    rfl
  · rw [entry.ports 8 (by decide),x.post.ports.2.2.2.1,lb]
    rfl

end DCH.Merger.Physical.PaperReplace.Direct
