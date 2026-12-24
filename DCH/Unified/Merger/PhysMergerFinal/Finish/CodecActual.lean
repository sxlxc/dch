module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLift
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Actual
import Mathlib.Tactic

/-! The returned contact locators form a genuine mixed upper-hull edge on every sufficiently small perturbation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

def asItem (o : OwnerRec) (l r : Loc) (item : Event) : CrossingWire.Item :=
  ⟨item,⟨o.leftSrc,l,r,o.rightSrc,false⟩,0,.nil⟩

def reassigned (o : OwnerRec) (src dst : Loc) : OwnerRec :=
  ⟨o.addr,src,dst,o.leftSrc,o.rightSrc⟩

theorem height_at {a b : Point} (adj : Adjacent (upperVertices S) a b)
    (col : q.1 ∈ Ioo a.1 b.1) (front : q ∈ upperHull S) :
    q.2 = edgeHeight a b q.1 := by
  have inner : InnerSpan (UpperChain S) q.1 :=
    ⟨⟨_,mem_upperChain.mpr adj.1,col.1⟩,_,mem_upperChain.mpr adj.2.1,col.2⟩
  exact (Rim.at_roof front inner).trans (edge_roof adj ⟨col.1.le,col.2.le⟩)

theorem AtDivider.contacts (div : AtDivider A τ o l r)
    (chain : ∀ d, DisjointCoreFront.ChainAt (y.lane d) τ (A.side d).toFinset)
    (now : Quartet y o l r) (side : o.leftSrc.side = o.left.side)
    (key : item.query.z = divider o l r)
    (order : Start.Ticket.OppositeEnds (asItem o l r item) τ src dst) :
    CrossingWire.Geometry (asItem o l r item).edges τ A src dst ∧
    OwnerRec.canonical τ A (reassigned o src dst) := by
  obtain ⟨p,mem,eq⟩ := div.hit
  rw [Inputs.equalities_sides _ o.left.side] at mem
  have west := now.left.eval (chain _).order
  have east := now.right.eval (chain _).order
  obtain ⟨a,b⟩ := div.cols
  rw [eq] at a b
  have ya := height_at west a mem.1
  have yb := height_at east b mem.2
  obtain ⟨opp,diff,lo,hi⟩ := order
  change src.side = o.leftSrc.side at opp
  change (src.eval τ).1 < item.query.z.evalX τ at lo
  change item.query.z.evalX τ < (dst.eval τ).1 at hi
  rw [key,eq] at lo hi
  have left := opp.trans side
  constructor
  · refine ⟨opp,?_⟩
    rw [left]
    obtain ⟨e,f,ep,fp,el,er,fl,fr⟩ := DisjointCoreCreate.Bridge.equalities west east a b ya yb
    refine ⟨e,f,ep.trans fp.symm,el.symm,fr.symm,?_,?_,?_,?_⟩
    · rw [fl,fr];rfl
    · rw [el,er];rfl
    · rw [ep];exact lo
    rw [ep];exact hi
  change dst.side = (!src.side) ∧ BridgeEvent (A.side src.side).toFinset
    (A.side dst.side).toFinset (src.eval τ) (dst.eval τ) (o.leftSrc.eval τ) (o.rightSrc.eval τ)
  refine ⟨diff,?_⟩
  rw [diff,left]
  exact .transverse _ _ p west east a b ya yb div.proper ⟨lo,hi⟩

structure Hit (y : Data) (o : OwnerRec) (l r src dst : Loc) (J : Inputs) (G : Finset Point)
    (item : Event) : Prop where
  left : src.side = o.left.side
  right : dst.side = (!o.left.side)
  geometry : ∀ᶠ τ in levels, CrossingWire.Geometry (asItem o l r item).edges τ
    (painted τ J G) src dst ∧ OwnerRec.canonical τ (painted τ J G) (reassigned o src dst) ∧
    (src.eval τ,dst.eval τ) ∈ (initialBridges (painted τ J G).left (painted τ J G).right).1
  spec : ∃ spec : CrossingWire.JobSpec y (asItem o l r item), spec.left = src ∧ spec.right = dst

theorem Answer.actual (found : Answer y o l r t item answer)
    (valid : Schedule.Valid base J.points [] item)
    (rows : ∀ d, FullLanes h d (y.lane d)) (tag : ∀ d, Tagged h (y.lane d) (y.jump d))
    (now : Quartet y o l r) (legal : J.Legal)
    (all : ∀ᶠ τ in levels, (∀ d, DisjointCoreFront.ChainAt (y.lane d) τ
      ((painted τ J G).side d).toFinset) ∧ AtDivider (painted τ J G) τ o l r) :
    ∃ src dst, Hit y o l r src dst J G item ∧
      t.reg (entryPort 1) = .ptr src.node ∧ t.reg (entryPort 2) = .ptr dst.node := by
  have rows : ∀ d, LaneRows h d (y.lane d) := fun d => (rows d).view
  have fst := inAll now.left.mem.1
  have lst := inAll now.right.mem.2
  have side := (Start.Ticket.lane_side (rows _) now.left.mem.1).1
  obtain ⟨spec,order⟩ := Start.Ticket.fixed_job (z:=asItem o l r item)
    rows tag fst lst found.starts.1 found.starts.2 valid found.located
  obtain ⟨_,west,east,_⟩ := order.exists
  have left : spec.left.side = o.left.side := west.trans side
  obtain ⟨_,hit⟩ := found.sound
  have key : DisjointCoreBack.contacts item = some
      (item.query.a answer.final.left.atIndex,item.query.b answer.final.right.atIndex) := by
    rw [DisjointCoreBack.contacts,hit.loop];rfl
  obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj (key.symm.trans spec.pair))
  refine ⟨_,_,⟨left,east.trans (congrArg Bool.not left),?_,spec,rfl,rfl⟩,
    found.left.trans (congrArg Word.ptr a),found.right.trans (congrArg Word.ptr b)⟩
  filter_upwards [all,order,Start.Ticket.solved valid,found.located,TieBookWrapper.padded legal G]
    with τ data opposite sol loc pad
  obtain ⟨_,sol⟩ := sol
  obtain ⟨geo,can⟩ := data.2.contacts data.1 now side found.sep opposite
  exact ⟨geo,can,Start.Ticket.actual sol spec rows tag fst lst found.starts.1 found.starts.2
    data.1 loc geo can pad⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
