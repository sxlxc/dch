module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowCenter
import Mathlib.Tactic

/-! Expose the two adjacent exterior samples for the physical splitter window. The retained address map relates every element, including the middle, to the current heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Reestablish

def readWindow (d : Bool) := Routine.seq 5 (pivotCursor d) locateBand

def fee (m : List Point) (b : Buffer) := 15*(m.length+b.middle.length)+76

structure Found (s : Mem) (xs : List Point) (box : Buffer) (addr : Point→ℕ) : Prop where
  thread : Thread s.heap xs addr
  previous : s.reg 173=name (box.previous.map addr)
  following : s.reg 174=name (box.following.map addr)

theorem read_window (s t : Mem) {L x d a m b loc base i j lo hi}
    (source : pivotInput s d x) (start : s.reg 147=wingEnd loc a)
    (heap : s.heap=t.heap) (chain : JoinedChain t base a m b loc)
    (sorted : L.Pairwise fun p q : Point => p.1<q.1) (c : Reestablish.Cursor L x)
    (span : InnerSpan L x) (repr : L=a.reverse++m++b)
    (left : ∀p∈a,p.1≤x) (right : ∀p∈b,x<p.1) (has : a≠[])
    (first : s.reg 60=.ptr i) (last : s.reg 61=.ptr j)
    (lower_ : Column s.heap i lo) (upper_ : Column s.heap j hi)
    (mid : x∈Set.Icc lo.1 hi.1) (none_ : s.reg 5=.nil) (z : s.reg 19=.scalar 0) :
    let box := c.collect lo.1 hi.1
    ∃v addr,(readWindow d).Runs s v (fee m box) s.size ∧ v.heap=s.heap ∧
      Found v L box addr ∧ (∀p∈a++b,addr p=loc p) ∧ ∀i : Reg,i.val<147 → v.reg i=s.reg i := by
  obtain ⟨addr,thread_,same⟩ := thread chain sorted repr
  have addrA : a.map addr=a.map loc := List.map_congr_left (fun _ hit => same _ (List.mem_append_left _ hit))
  have ready : s.reg 147=wingEnd addr a := by rw [start,wingEnd,wingEnd,addrA]
  obtain ⟨u,firstRun,hu,prev,next,held⟩ := pivot_cursor s source ready sorted
    (heap ▸ thread_) c span repr left right has none_ z
  obtain ⟨pieces⟩ := thread_.divide c.repr (s:=u) (hu.trans heap) ∅ rfl
  obtain ⟨v,secondRun,hv,prev',next',kept⟩ := locate_band u u rfl pieces
    ((held _ (by decide)).trans first) ((held _ (by decide)).trans last)
    (hu ▸ lower_) (hu ▸ upper_) prev next ((held _ (by decide)).trans none_) ((held _ (by decide)).trans z)
  obtain ⟨prior,_,after_,length⟩ := stitch_slice (a:=c.before) (b:=c.after) (c:=[]) mid sorted
    (by simpa using c.repr) (fun p m => (c.lower p m).trans mid.2) (by simp) (fun p m => mid.1.trans_lt (c.upper p m)) c
  have peak : u.size=s.size := congrArg (fun h : Storage => h.keys.card) hu
  have both := Routine.seq_runs 5 firstRun secondRun
  refine ⟨v,addr,both.mono (by unfold fee;omega) (by omega),hv.trans hu,⟨?_,?_,?_⟩,same,?_⟩
  · rw [hv,hu,heap];exact thread_
  · rw [prior,prev',wingEnd,List.head?_map]
  · rw [after_,next',wingEnd,List.head?_map]
  exact fun i low => (kept i (by omega)).trans (held i low)

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
