module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecActual
import Mathlib.Tactic

/-! Recover both logical and compressed views for the guarded bridge query. -/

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

structure Prepared (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b : Bool) (p : Point) (pkt : List Point) (h g : Heap) (x y : Data)
    (a : Anchors) (lo hi : Loc) (vs : List Loc) (done_ : Heap) : Prop where
  inside : Inside root I J K G u b false p pkt h g x a lo hi
  model : Forecast x y I J K G b false a lo hi pkt vs
  guard : Guard y done_ J G
  archive : ArchiveState x root done_ []
  logical : ∃ q, Compressed y q done_ ∧ (∀ d, FullLanes q d (y.lane d)) ∧
    ∀ d, Tagged q (y.lane d) (y.jump d)

variable {done_ : Heap}

theorem Unhooked.ready {s t : FrontMem}
    (out : Unhooked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e done_) :
    ∃ data, data.lane = y.lane ∧ data.cuts = y.cuts ∧
      Prepared root I J K G u b p pkt h g x data a lo hi vs done_ := by
  obtain ⟨data,lanes,cuts,model,guard⟩ := out.guarded
  obtain ⟨_,_,⟨_,_,_,_,_,w⟩,_,mask,bl,_⟩ := out.prior
  obtain ⟨q,packed,_,rows,nodes⟩ := w.restore mask bl out.nodes
  refine ⟨data,lanes,cuts,w.inside,model,guard,out.archive,q,packed.change ?_,?_,?_⟩
  · intro i _
    unfold Deep
    rw [lanes]
  · rw [lanes]
    exact rows
  intro d
  apply (guard.1 d).move
  rw [lanes]; exact nodes d

open PhysMergerImpl.Phase (ticks)

structure Contact (y : Data) (J : Inputs) (G : Finset Point) (o : OwnerRec)
    (left right : Word) (work : ℕ) (verify : Event → Prop) : Prop where
  found : ∃ l r src dst item answer, ∃ v : Device, Quartet y o l r ∧
    Hit y o l r src dst J G item ∧ Answer y o l r v item answer ∧
    left = .ptr src.node ∧ right = .ptr dst.node ∧ work = ticks answer ∧ verify item

theorem Prepared.search {bank : Fin Queue.R → Word}
    (w : Prepared root I J K G u b p pkt h g x y a lo hi vs done_)
    (mem : o ∈ DisjointCoreFront.owners x)
    (inc : Contains done_ m.heap) (ptr : m.reg 0 = .ptr o.addr) (nil : bank Queue.null = .nil) :
    ∃ v k, resolve.Runs (m.extend bank) v (k + 315) (m.size + 3) ∧ v.heap = m.heap ∧
      Contact y J G o (v.reg (entryPort 1)) (v.reg (entryPort 2)) k (Measured m.heap J.points) := by
  obtain ⟨l,r,old⟩ := pick_quartet w.inside.layout mem
  have now := w.inside.quartet w.model mem old
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mem
  obtain ⟨v,item,answer,run,hp,found,measure⟩ := w.guard.resolve_runs w.model w.inside.layout
    mem old now (owner_read w.archive mz own) inc ptr nil
  have valid := measure.choose_spec.choose_spec.1
  obtain ⟨q,_,rows,tag⟩ := w.logical
  have div := guarded_divider w.inside.layout w.guard mem old now
  obtain ⟨src,dst,hit,left,right⟩ := found.actual valid rows tag now w.inside.call.pivot.2.2.2
    ((w.guard.2.2.and div).mono fun _ ok => ⟨ok.1.1,ok.2⟩)
  exact ⟨v,_,run,hp,⟨l,r,src,dst,item,answer,v,now,hit,found,left,right,rfl,measure⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
