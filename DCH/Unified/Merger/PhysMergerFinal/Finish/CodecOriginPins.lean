module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLanes
import Mathlib.Tactic

/-! A lane splice preserves cache pins at surviving vertices and initializes fresh caches with nil. -/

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

open Crossing
variable {final done_ : Heap} {ws : Port → Word}
  (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)

include w
theorem Linked.cacheSource (m : v ∈ y.lane d) :
    ∃ row, (laneHeap a (tab a.pivot) h patch lo hi e).lookup v.cache = some row ∧
      (row 8 = .nil ∨ v ∈ x.lane d ∧ h.lookup v.cache = some row) := by
  obtain ⟨_,_,live,_⟩ := w.graph
  obtain ⟨_,ready,_⟩ := w.packet
  have join := w.join
  rcases w.parts m with ⟨m,ne⟩|⟨rfl,m⟩
  · have mv := inAll m
    have rem := mem_remaining.mpr ⟨mv,ne⟩
    obtain ⟨_,lk,_⟩ := (join.old.stored v rem).1
    have mc := Finmap.mem_of_lookup_eq_some lk
    have avoid {z : Loc} (mz : z ∈ remaining x a.pivot) : Avoids v.cache (pins z) :=
      let mem := (mem_remaining.mp mz).1
      ⟨(live.graph.separate mem mv).1.symm,(node_apart live.graph mv mem).2⟩
    have fresh (z) (mz : z ∈ vs) : Avoids v.cache (pins z) := join.old_away mc mz
    have free : v.cache ∉ patch := fun hit => join.dis _ hit mc
    simp only [stripped,Anchors.rest,Finmap.mem_erase] at mc
    simp only [stripped,Anchors.rest,Finmap.lookup_erase_ne mc.1,
      Finmap.lookup_erase_ne mc.2.1,Finmap.lookup_erase_ne mc.2.2.1,Finmap.lookup_erase_ne mc.2.2.2.1] at lk
    refine ⟨_,?_,Or.inr ⟨m,lk⟩⟩
    rw [laneHeap,join.ends.away (avoid join.left) (avoid join.right) fresh,
      Finmap.lookup_union_right free,stripped,Anchors.rest,Finmap.lookup_erase_ne mc.1,
      Finmap.lookup_erase_ne mc.2.1,Finmap.lookup_erase_ne mc.2.2.1,Finmap.lookup_erase_ne mc.2.2.2.1]
    exact lk
  obtain ⟨_,_,lk⟩ := ready.pointers.info v m
  have mc := Finmap.mem_of_lookup_eq_some lk
  refine ⟨cacheRow v,?_,Or.inl rfl⟩
  rw [laneHeap,join.ends.away (join.new_away mc join.left) (join.new_away mc join.right)
    (ready.avoid m)]
  exact TieBookWrapper.leftRead lk

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
