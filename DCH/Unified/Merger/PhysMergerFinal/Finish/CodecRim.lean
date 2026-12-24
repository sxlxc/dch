module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecTracks
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedNames
import Mathlib.Tactic

/-! Recover the logical compressed heap, stable locator names and exact replacement interval. -/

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

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

variable {win : Hull.Window} {ll rr : Option Refit}

open TieBookWrapper (values delivered)
variable {u' : Name} {edgeList : List Hull.Edge}

open TwoPhaseEngine
variable {q : Heap}

variable {nextData : Data}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)

include w
theorem Repaired.logical : ∃ q, Compressed y q (dressed ll rr done_) := by
  obtain ⟨_,phase,_⟩ := w.prior
  obtain ⟨z,mask,_⟩ := phase.ready.logical
  exact ⟨_,dressed_mask ll rr mask⟩

theorem Repaired.rim (lane : nextData.lane = y.lane) (D : Directory) :
    ∃ u' stream, IndexedHull.Names nextData J G u' ∧
      (∀ z ∈ I.visible, z ≠ p → u' z = u z) ∧
      IndexedHull.Updated x {nextData with hull := stream} win D I J K G p u u' := by
  obtain ⟨_,phase,_⟩ := w.prior
  have inside := phase.ready.inside
  have model := phase.ready.model
  obtain ⟨_,_,_,live,_⟩ := inside.layout.physical
  have stable : IndexedHull.Stable x nextData (u p) := by
    intro d v mv ne
    have off : v ≠ a.pivot := fun e => ne ((congrArg Loc.addr e).trans inside.pointer)
    rw [lane]
    exact ⟨v,retain model mv off,rfl,rfl,rfl⟩
  have src : ∀ d, (nextData.lane d).map Loc.point = DisjointCore.source J G d := by
    rw [lane];exact model.src
  obtain ⟨u',names,keep⟩ := IndexedHull.choose_names inside.layout.logical live.graph
    inside.call stable src
  obtain ⟨stream,rim⟩ := IndexedHull.rebuild inside.layout.logical live.graph inside.call
    w.window.old stable.survives keep names D
  exact ⟨u',stream,names,keep,rim⟩

theorem Repaired.routeKeys (mask : Compressed y q (dressed ll rr done_)) :
    q.keys.card + f.keys.card + 4 = s.size + 4*pkt.length := by
  rw [←mask.keys,←w.split.size]; exact w.size

omit w in
theorem rewind (ov : SpineOverlay nextData base (finalHeap win D I J G u' p q)) :
    IndexedHull.Reads base q := by
  intro i j word lk test
  obtain ⟨r,rd,val⟩ := lk
  obtain ⟨row,read,eq⟩ := ov.rows _ _ rd
  have same : row j = r j := by
    rcases eq j with e|⟨ge,nil,_⟩
    · exact e
    rcases test with low|⟨_,ne⟩
    · omega
    exact (ne (val.symm.trans nil)).elim
  have current : Hull.Field (finalHeap win D I J G u' p q) i j word :=
    ⟨_,read,same.trans val⟩
  exact IndexedHull.before_sew _ (win.edges (values D J G u') (delivered I J p))
    (IndexedHull.before_poke current (by omega)) test

theorem Repaired.path (mask : Compressed y q (dressed ll rr done_))
    (graph : LiveGraph nextData root base outer tab)
    (logic : Logical nextData J G u')
    (ov : SpineOverlay nextData outer (finalHeap win D I J G u' p q))
    (lane : nextData.lane = y.lane)
    (iv : IndexedHull.Interval win (values D J G u') (delivered I J p) nextData) :
    IndexedHull.Path y q win.pre win.post (win.edges (values D J G u') (delivered I J p)) := by
  have same (d) : DisjointCoreFront.nodes nextData d = DisjointCoreFront.nodes y d := by rw [DisjointCoreFront.nodes,lane];rfl
  exact IndexedHull.Commit.route ⟨graph.graph,graph.placed,graph.owners,same,
    IndexedHull.Reads.atLoc (rewind ov),w.tracks mask⟩ logic iv

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
