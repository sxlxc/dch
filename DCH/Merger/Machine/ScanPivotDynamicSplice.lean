module

public import DCH.Merger.Machine.ScanPivotDynamicAlign
import Mathlib.Tactic

/-! The actual source splice, the suspended special query and its later activation, followed by the full recorded refinement. The only input trees are the two archived wings from the old source. The inserted addresses are read from the posted source run. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter BridgeCode.Capture

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi erased : Point} {L : List Point} {handle : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)}
variable {T : Finset Point} {G : Finset Shortcut}
  {p q : PointCertificate (U.side d).toFinset T G} {read : ℝ → SiteInput (U.side d).toFinset} {s : GapState read p q}
  {sep : p.right.1<q.left.1} {full : Slice (SiteInput (U.side d).toFinset)} {rows : SliceRows p.origin q.origin full}
  {frame : CandidateFrame ans.state.other p.origin q.origin full}
  {keys : s.keys=full.items.map (fun u => u.p.1)}
  {l r : Tower Ptr 0}
  {E : Finset Point} {env : EdgeWindows (U.side d).toFinset E} {events : List (PhaseEvent (U.side d).toFinset T G)}
  {bands : List (StoredBand (U.side d).toFinset T G)} {ticks_ : ℕ}
local notation "cell_" => HeldCell.joined p q read s sep full rows frame keys
local notation "st_" => Archived.saved (HeldCell.active cell_)
local notation "xs_" => segmentOf (layout ans.state d) full
local notation "heap_" => ans.state.source.heap
local notation "loc_" => ans.state.loc


private theorem labels (ok : w.Valid) :
    (cells d w.source.A w.source.B).map Cell.point=UpperChain (I.side d).toFinset := by
  obtain ⟨_,rep⟩ := ok.bridge.ready
  rw [←ok.legal.side_canonical]
  exact rep.side_points _

def Executed (log : RecordedEvents env (.selected p) (.selected q) (st_) events) (cost later : ℕ) : Prop :=
  ∃(t m : Mem) (packet : List Ptr) (y : Joined Ptr) (k u : ℕ) (book : List Ordinary.Descriptor),
    SourceRun w.source.heap d handle L reuse t m ∧ Packet m packet (2*L.length+1) ∧
    let z : Joined Ptr := ⟨l,packet,r⟩
    z.rows=(xs_).map Ptr.cell ∧ packet.length=L.length ∧
    Special z (source (heap_) (xs_)) (evaluate (heap_) (some p.right) (some q.left))
      (header z).1.input z.start z.stop (.pause y) k ∧
    Ordinary.Visit (heap_) (loc_) env log (xs_) (pointer y (xs_) (numericToken (st_)))
      (opening (st_) y.start y.stop true+y.saved) book u later ∧
    Ordinary.Archive (heap_) (loc_) bands book later ∧
    cost=2*L.length+1+4+(header z).2+k+(header y).2+u

theorem splice (edit : CandidateRead.Delivered w handle lo erased hi L reuse ans)
    (prior : w.Valid) (after : ans.state.Valid)
    {left right : Slice (SiteInput (I.side d).toFinset)}
    (lb : left.data=w.other.data) (rb : right.data=w.other.data)
    (goneL : erased∉left.items.map SiteInput.p) (goneR : erased∉right.items.map SiteInput.p)
    (leftLayout : items l=(segmentOf (layout w d) left).map Ptr.cell)
    (rightLayout : items r=(segmentOf (layout w d) right).map Ptr.cell)
    {ys : List ℝ} (j : SplitterJoin.Closed ys)
    (first : j.blocks.left.tree.items=left.items.map (fun u => u.p.1))
    (middle : j.blocks.fresh=L.map Prod.fst)
    (last : j.blocks.right.tree.items=right.items.map (fun u => u.p.1))
    (cols : s.keys=ys) (a : JoinQuery j p q read) (later : Closed ℝ ys)
    (said : a.answer=.pause later) (stored_ : HEq s.splitter later)
    {log : RecordedEvents env (.selected p) (.selected q) (st_) events}
    (clock : log.Output bands ticks_) :
    ∃k n,Executed (w:=w) (handle:=handle) (L:=L) (reuse:=reuse) (ans:=ans) (l:=l) (r:=r) (bands:=bands) log k n ∧
      k+n≤Dynamic.bank l+Dynamic.bank r+160*L.length+104+20068*ticks_ := by
  subst ys
  obtain rfl := eq_of_heq stored_
  obtain ⟨t,m,begin_,post,_⟩ := edit
  have order := j.contents
  rw [SplitterJoin.Blocks.items,first,middle,last,keys] at order
  obtain ⟨packet,gather_,len,seq⟩ := aligned post (labels prior) (labels after) lb rb
    frame.backing goneL goneR order
  let z : Joined Ptr := ⟨l,packet,r⟩
  have ids : z.rows=(xs_).map Ptr.cell := by
    rw [Joined.rows]
    change items l++packet++items r=_
    rw [leftLayout,rightLayout]
    exact seq
  have win : Window (heap_) (loc_) full (xs_) := (stored after).2.slice frame.backing
  have oldWin : Window w.source.heap w.loc left (segmentOf (layout w d) left) :=
    (stored prior).2.slice lb
  have ls : z.start=j.blocks.left.size := by
    change (items l).length=_
    rw [leftLayout,List.length_map,oldWin.length,j.blocks.left.size_ok,first,List.length_map,
      Slice.length_items]
  have rs : z.stop=j.stop := by
    rw [Joined.stop,ls,j.stop_ok,middle,List.length_map]
    exact congrArg _ len
  obtain ⟨y,book,k,u,n,run,_,visit,archive,paid⟩ := pipeline win ids ls rs a said clock
  refine ⟨_,_,⟨t,m,packet,y,k,u,book,begin_,gather_,ids,len,?_,visit,archive,rfl⟩,?_⟩
  · change Special z _ _ _ z.start z.stop _ _
    rw [ls,rs]
    exact run
  · change 2*L.length+1+4+(header z).2+k+(header y).2+u+n≤_
    change _≤Dynamic.bank l+Dynamic.bank r+158*packet.length+99+20068*ticks_ at paid
    omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
