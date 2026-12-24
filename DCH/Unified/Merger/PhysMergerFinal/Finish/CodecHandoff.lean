module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRim
import Mathlib.Tactic

/-! The post-edit graph itself certifies that the incoming compressed heap will take the required hull path. -/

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
theorem Repaired.route (mask : Compressed y q (dressed ll rr done_))
    (graph : LiveGraph nextData root base outer tab)
    (logic : Logical nextData J G u') (bases : Bases D J nextData outer)
    (ov : SpineOverlay nextData outer (finalHeap win D I J G u' p q))
    (lane : nextData.lane = y.lane)
    (iv : IndexedHull.Interval win (values D J G u') (delivered I J p) nextData) :
    Route y win D I J G p u' q := by
  obtain ⟨_,phase,_⟩ := w.prior
  have keys := ov.keys
  simp only [finalHeap,Hull.Window.heap,updField_keys,Hull.domain] at keys
  have key (i) (m : i ∈ nextData.hull.map Loc.addr) : i ∈ q.keys ∧ i ≠ root := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    have n := graph.graph.hull mv
    obtain ⟨_,rd,_⟩ := (vertex graph ov n).loc
    have inside := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
    simp only [finalHeap,Hull.Window.heap,updField_keys,Hull.domain] at inside
    have dis := (List.nodup_cons.mp graph.graph.unique).1
    refine ⟨inside,fun e => dis ?_⟩
    rw [←e]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem n))))
  have sub := iv.sublist
  refine ⟨w.path mask graph logic ov lane iv,w.tracks mask,
    ⟨graph.graph.simple.sublist sub,fun _ m => (key _ (sub.subset m)).1⟩,?_,?_,?_⟩
  · rw [w.window.rootAt,keys]
    exact Finmap.mem_keys.mpr (graph.placed.old (Finmap.mem_of_lookup_eq_some graph.graph.header))
  · intro m
    exact (key _ (sub.subset (.tail _ m))).2 w.window.rootAt
  obtain ⟨legal,eq⟩ := ordinaryEdit phase.ready.inside.call
  intro z m
  obtain ⟨v,n,pt,id⟩ := logic.names _ (TieBookWrapper.delivered_mem legal eq _ m)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
  obtain ⟨b,virtual,_,_,_,_,row⟩ := (graph.graph.lanes _).cells i hi
  have real_ : (nextData.lane (Tie.leader J G z))[i].base ≠ none := by
    rw [Ne,virtual,Loc.virtual,pt,real];split_ifs <;> simp
  obtain ⟨k,addr⟩ := Option.ne_none_iff_exists'.mp real_
  have link := (bases.realBase _ (inAll n) k addr).2
  rw [pt] at link
  have lk := graph.placed.loc _ (List.mem_toFinset.mpr (inAll n)) _ row
  have fst : Hull.Field outer _ 0 (optPtr (nextData.lane (Tie.leader J G z))[i].base) :=
    ⟨_,lk,rfl⟩
  have bit : Hull.Field outer _ 4 (TieBookWrapper.bit (nextData.lane (Tie.leader J G z))[i].side) :=
    ⟨_,lk,rfl⟩
  rw [addr,link,id] at fst
  rw [b,id] at bit
  exact ⟨rewind ov fst (.inl (by decide)),rewind ov bit (.inl (by decide))⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
