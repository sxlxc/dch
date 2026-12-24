module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRequired
import Mathlib.Tactic

/-! Every surviving cache retains its pin field through the deep edit. -/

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

section
open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane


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
theorem Linked.preserveCache (m : v ∈ x.lane d) (ne : v ≠ a.pivot) :
  ∃ row, (laneHeap a (tab a.pivot) h patch lo hi e).lookup v.cache = some row ∧
    h.lookup v.cache = some row := by
  obtain ⟨_,_,live,_⟩ := w.graph
  have join := w.join
  have mv := inAll m
  have rem := mem_remaining.mpr ⟨mv,ne⟩
  obtain ⟨_,lk,_⟩ := (join.old.stored v rem).1
  have mc := Finmap.mem_of_lookup_eq_some lk
  have avoid {z : Loc} (mz : z ∈ remaining x a.pivot) : DisjointCoreWindow.Avoids v.cache (pins z) :=
    let mem := (mem_remaining.mp mz).1
    ⟨(live.graph.separate mem mv).1.symm,(node_apart live.graph mv mem).2⟩
  have fresh (z) (mz : z ∈ vs) : DisjointCoreWindow.Avoids v.cache (pins z) := join.old_away mc mz
  have free : v.cache ∉ patch := fun hit => join.dis _ hit mc
  simp only [stripped,Anchors.rest,Finmap.mem_erase] at mc
  simp only [stripped,Anchors.rest,Finmap.lookup_erase_ne mc.1,
    Finmap.lookup_erase_ne mc.2.1,Finmap.lookup_erase_ne mc.2.2.1,Finmap.lookup_erase_ne mc.2.2.2.1] at lk
  refine ⟨_,?_,lk⟩
  rw [laneHeap,join.ends.away (avoid join.left) (avoid join.right) fresh,
    Finmap.lookup_union_right free,stripped,Anchors.rest,Finmap.lookup_erase_ne mc.1,
    Finmap.lookup_erase_ne mc.2.1,Finmap.lookup_erase_ne mc.2.2.1,Finmap.lookup_erase_ne mc.2.2.2.1]
  exact lk

end

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


variable
  (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
  (unique : ((Codec.candidate x y ll rr stream).ids root).Nodup)

include w pro unique
theorem Repaired.preservePin (m : v ∈ y.lane d) (prev : v ∈ x.lane d)
    (ne : v ≠ a.pivot) (rd₀ : h.lookup v.cache = some row) :
    Hull.Field (finalHeap win D I J G u' p q) v.cache 8 (row 8) := by
  have mask := pro.mask
  obtain ⟨_,z,_⟩ := w.prior
  obtain ⟨old,_,_,_,phase,lane,_⟩ := z.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_,packed,bl,_⟩ := phase.prior
  have oldMem : v ∈ old.lane d := by rw [←lane];exact m
  obtain ⟨r,rd,origin⟩ := link.preserveCache prev ne
  have pin : Hull.Field done_ v.cache 8 (r 8) :=
    ⟨_,(link.unwritten oldMem bl).2.trans (packed.read rd),compress_other (by decide)⟩
  obtain ⟨_,lk,same⟩ := applied_pin rr (applied_pin ll pin)
  obtain ⟨t,get⟩ := Finmap.mem_iff.mp (mask.mem.mp (Finmap.mem_of_lookup_eq_some lk))
  cases Option.some.inj (lk.symm.trans (mask.read get))
  have eq : t 8 = r 8 := (compress_other (by decide)).symm.trans same
  cases Option.some.inj (origin.symm.trans rd₀)
  obtain ⟨head,edges⟩ := pro.free_pin unique (inAll m)
  have pin : Hull.Field q v.cache 8 (row 8) := ⟨_,get,eq⟩
  exact (pin.sew fun e me => ⟨.inr (by decide),.inl (edges e me)⟩).keep (.inl head)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
