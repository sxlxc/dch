module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRepair
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedHull
public import DCH.Unified.Merger.SpineBack.Routine
public import DCH.Unified.Merger.TwoPhaseEngine.FrontWireBank
import Mathlib.Tactic

/-! The indexed hull walk and the field-8/9 sewing program commute with compression. -/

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

theorem packField {j : Fin 10} {w : Word} (mask : Compressed y h g)
    (field : Hull.Field h i j w) (ne : j ≠ 7) : Hull.Field g i j w := by
  obtain ⟨_,rd,eq⟩ := field
  exact ⟨_,mask.read rd,(compress_other ne).trans eq⟩

theorem packPath (mask : Compressed y h g) (path : IndexedHull.Path x h i j edgeList) :
    IndexedHull.Path x g i j edgeList := by
  have point {i} (a : Hull.PointAt x h i) : Hull.PointAt x g i :=
    ⟨mask.keys.symm ▸ a.1,a.2⟩
  induction path with
  | stop m => exact .stop (point m)
  | next m ne step _ ih =>
    refine .next (point m) ne ?_ ih
    obtain ⟨_,index,choice⟩ := step
    refine ⟨_,packField mask index (by decide),?_⟩
    rcases choice with ⟨nil,next_⟩|⟨k,v,ptr,slot,contact,eq⟩
    · exact .inl ⟨packField mask nil (by decide),packField mask next_ (by decide)⟩
    exact .inr ⟨k,v,packField mask ptr (by decide),packField mask slot (by decide),contact,eq⟩

theorem packSew (mask : Compressed y h g) (es : List Hull.Edge) :
    Compressed y (Hull.sew h es) (Hull.sew g es) := by
  induction es generalizing h g with
  | nil => exact mask
  | cons e es ih =>
    exact ih ((mask.update _ 9 _ (fun _ _ _ => by decide)).update _ 8 _ (fun _ _ _ => by decide))

theorem packWindow (mask : Compressed y h g) (z : Hull.Window) (v : TieBookWrapper.Data)
    (ps : List Point) : Compressed y (z.heap v ps h) (z.heap v ps g) :=
  (packSew mask _).update _ _ _ (fun _ _ _ => by decide)

theorem Surveyed.nodes (w : Surveyed root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂)
    (m : i ∈ nodes y d) : ¬ Deep y i := by
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨old,_,_,_,phase,lane,_⟩ := w.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_⟩ := phase.prior
  have n := (link.node (link.source (d:=d) (v:=v) (by rw [←lane];exact mv))).1
  unfold Deep
  rw [lane];exact n

structure Route (y : Data) (win : Hull.Window) (D : Directory) (I J : Inputs)
    (G : Finset Point) (p : Point) (u' : Name) (q : Heap) : Prop where
  path : IndexedHull.Path y q win.pre win.post (win.edges (values D J G u') (delivered I J p))
  tracks : DisjointCoreBack.Tracks y y.jump q
  ready : Hull.Ready win (values D J G u') (delivered I J p) q

theorem Repaired.input {q : Heap}
    (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)
    (mask : Compressed y q (dressed ll rr done_)) (route : Route y win D I J G p u' q) :
    IndexedHull.Input false y y.jump win [] (values D J G u') (delivered I J p)
      t.heap (dressed ll rr done_) f := by
  obtain ⟨_,phase,_⟩ := w.prior
  obtain ⟨path,tracks,⟨line,top,off,payload⟩⟩ := route
  refine ⟨packPath mask path,tracks.move (fun _ _ m => mask.keep (phase.nodes m)),
    ⟨f,w.split,rfl⟩,⟨⟨line.nd,?_⟩,?_,off,?_⟩,by simp⟩
  · rw [mask.keys];exact line.live
  · rw [mask.keys];exact top
  intro q m
  exact ⟨packField mask (payload q m).1 (by decide),packField mask (payload q m).2 (by decide)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
