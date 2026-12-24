module
public import DCH.Unified.Merger.DisjointCoreWindow.FrontGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open Opening SideQueue CutList RetireQueue SearchBounds DisjointCoreTwoPhase Filter

/-- The physical scan together with the exact input of the stationary
two-phase pass. The saved tape and the caller split refer to the final heap. -/
structure WindowOutput (r : ℕ) (I J : Inputs) (K G : Finset Point) (b flip : Bool)
    (p : Point) (xs : List Point) (u u' : Name) (f : Heap) (x data : Data)
    (a : Anchors) (lo hi : Loc) (zs ys : List SiteData) (v q s t : Mem)
    (m : ℕ) (gone : Finset ℕ) (d : WindowData) : Prop extends
    Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone where
  lanes : d.lane = data.lane
  exterior : d.exteriorSites = data.archive
  original : d.windowSites = side zs (!b)
  split : ∃ k, Split t.heap k (d.directory ∪ f) ∧ d.directory.Disjoint f ∧
    (∀ i ∈ ys.flatMap SiteData.ids, i ∈ k) ∧
    ArchivePath.Chains k (fun j => (d.exteriorSites j).map SiteData.addr)
  small : 1 ≤ ys.length ∧ ys.length ≤ 24
  phase : TwoPhaseInput (phaseView t) d J G (x.reserve - archiveReserve (side zs b))
    ys I K (!b) p xs flip (surcharge m)

variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ} {d : WindowData}

/-- The two extreme node pointers are distinct from the four index bounds. -/
def FenceNodes (t : Mem) (data : Data) :=
  saved (phaseView t) (Emit.source 8) = optPtr ((data.lane false).map Loc.node).getLast? ∧
  saved (phaseView t) (Emit.source 9) = optPtr ((data.lane true).map Loc.node).head?

theorem Scanned.output
    (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
    (edit : PerturbedEdit I K b p xs J G flip)
    (lane : d.lane = data.lane) (ext : d.exteriorSites = data.archive)
    (queue : d.windowSites = side zs (!b))
    (sp : Spliced d J G (x.reserve - archiveReserve (side zs b)))
    (wait : Waiting (phaseView t) {d with windowSites := ys} J G (d.reserve + surcharge m))
    (split : ∃ k, Split t.heap k (d.directory ∪ f) ∧ d.directory.Disjoint f ∧
      (∀ i ∈ ys.flatMap SiteData.ids, i ∈ k) ∧
      ArchivePath.Chains k (fun j => (d.exteriorSites j).map SiteData.addr))
    (plans : ∀ᶠ τ in levels, Nonempty (Alignment τ I J K G (!b) p xs flip data s (side zs (!b))))
    (inner : ∀ z ∈ ys, z.inner.Sublist (data.lane z.polarity))
    (read : ∀ z ∈ ys, ∀ rest, Split t.heap z.storage rest →
      Reads (rest.erase z.addr) (data.lane z.polarity) z)
    (partition : ∃ caller, WindowPartition (phaseView t) d data r caller ys)
    (nodes : FenceNodes t data) (credit : surcharge m ≤ C_win_res * (1+xs.length)) :
    WindowOutput r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone d := by
  obtain ⟨caller,layout⟩ := partition
  obtain ⟨_,_,core,body,_,_,direct,_⟩ := layout.layout
  have full (j) : Direct.Live data t.heap j := by
    apply (direct j).mono
    intro i row lk
    apply core.read
    rw [body.eq,rows_union_comm body.sep]
    exact TieBookWrapper.leftRead lk
  obtain ⟨τ,⟨plan⟩⟩ := plans.exists
  have staged := plan.cursors
  have len := (out.batch.aligned staged plan.faces).length_eq
  rw [show data.lane (!(!b)) = data.lane b by simp] at staged
  have frame := out.opened lane queue sp wait staged len inner read full
  refine ⟨out,lane,ext,queue,split,plan.size out.batch,frame,by simpa using edit,
    out.uniform,?_,credit,?_,fun _ mem cl _ => (out.site mem).closed cl,
    fun _ mem j act => (out.noWalk mem j act).elim,?_,data,r,caller,lane.symm,layout,?_⟩
  · rw [queue,out.reserve]
  · rw [queue];exact out.marks
  · obtain ⟨br,wide,ll,lh,rl,rh,phy,sub,off,stored,_⟩ := out.search lane
    refine ⟨br,⟨ll,lh,rl,rh,?_,?_⟩,phy,sub,off,stored⟩
    · rw [nodes.1,← lane,← wide.west,br.last];rfl
    rw [nodes.2,← lane,← wide.east,br.first];rfl
  filter_upwards [plans] with τ plan
  obtain ⟨w,eq,_⟩ := plan.some.realize (t:=t) out.batch
  exact ⟨w,eq⟩

end DCH.Unified.Merger.DisjointCoreWindow
