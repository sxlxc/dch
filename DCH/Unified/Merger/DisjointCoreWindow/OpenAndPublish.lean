module
public import DCH.Unified.Merger.DisjointCoreWindow.OpenTree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open InitLane (Wide)

namespace PacketSite

def start (side high : Bool) : Routine 35 10 :=
  .seq 8 (treeBuild.bank 3) (.seq 8 ((install side high).toRoutine 8) (publishRay high))

structure Prepared (s : Wide) (z : SiteData) (h f : Heap) (high : Bool) (vs : List Loc)
    (r : ℝ) (cs : List ℕ) : Prop where
  empty : z.storage = ∅ ∧ z.handle = .nil ∧ z.inner = []
  part : Split s.heap h f
  ready : ∃ p q, SiteReady h z high p q
  current : s.reg 32 = .ptr z.addr
  path : Path s.heap (s.reg 1) (s.reg 0) vs
  radius : s.reg 2 = .scalar r
  ord : (vs.map (key r)).Pairwise (· < ·)
  rays : Ray.Input f (s.reg 34) (.ptr (boundary z high).vertex.addr) cs

structure Published (s t : Wide) (z : SiteData) (h f : Heap) (side high : Bool)
    (vs : List Loc) (r : ℝ) (cs : List ℕ) (w : ℕ) : Prop where
  head : t.reg 3 = .ptr z.addr
  state : ∃ root n a l u rays first last,
    let y := opened z side vs (vs.map (key r)) root n a
    Rep y.handle l u y.entries n a ∧ y.splitterPhi = fastSplitter.openPhi y.entries n ∧
    Ray.RowsAt rays first last .nil cs.reverse ∧ rays.keys.card = cs.length ∧
    Split t.heap (queueHeap h y high l u first last (s.reg 33) (s.reg 34)) (rays ∪ (a ∪ f)) ∧
    rays.Disjoint (a ∪ f) ∧ a.Disjoint f ∧
    w + siteReserve y ≤ (treeRate+78)*(1+vs.length) + 16*cs.length + 44

variable {s : Wide} {z : SiteData} {h f : Heap} {high : Bool} {vs : List Loc} {r : ℝ} {cs : List ℕ}

theorem start_runs (input : Prepared s z h f high vs r cs) (side : Bool) :
    ∃ t w, (start side high).Runs s t w (s.size+2*vs.length+1+cs.length) ∧
      Published s t z h f side high vs r cs w := by
  obtain ⟨p,q,rd⟩ := input.ready
  obtain ⟨u,n,a,w,one,part,rep,fee,cur,prev,stop⟩ := treeWide input.path input.radius input.ord
  have split := part
  rw [input.part.eq] at split
  obtain ⟨site,dis⟩ := split.swap input.part.sep
  obtain ⟨y,two,sp,ready,ptr,hd,end_,prev',stop',sz⟩ :=
    install_runs rd site (cur.trans input.current) side vs (vs.map (key r)) n a
  let b := opened z side vs (vs.map (key r)) (u.reg 0) n a
  have ray : Ray.Input y.heap (y.reg 1) (y.reg 0) cs := by
    rw [hd,end_,stop]
    have eq : boundary b high = boundary z high := by cases high <;> rfl
    rw [show boundary (opened z side vs _ _ _ _) high = boundary z high from eq]
    exact input_embed sp (input_embed (show Split (a ∪ f) a f from ⟨rfl,dis⟩) input.rays)
  obtain ⟨t,rays,i,j,three,top,rows,count,sep,frame⟩ := publishRay_runs ready sp ptr ray
  rw [prev',stop',prev,stop] at frame
  have ne : z.addr ≠ (boundary b high).addr := ready.diff
  unfold queueHeap at frame
  dsimp only at frame
  rw [Finmap.insert_insert_of_ne _ ne] at frame
  have compact (h : Heap) (r q : Row) : (h.insert z.addr r).insert b.addr q = h.insert b.addr q :=
    Finmap.insert_insert _
  rw [compact] at frame
  have size := one.output_size
  refine ⟨t,_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two three)).mono le_rfl
    (by omega),top,u.reg 0,n,a,u.reg 24,u.reg 25,rays,i,j,?_,rfl,rows,count,frame,sep,dis,?_⟩
  · change Rep _ _ _ ((vs.map (key r)).zip (vs.map fun v => Word.ptr v.cache)) _ _
    rw [entries];exact rep
  simp only [siteReserve,opened,entries]
  omega

end PacketSite

end DCH.Unified.Merger.DisjointCoreWindow
