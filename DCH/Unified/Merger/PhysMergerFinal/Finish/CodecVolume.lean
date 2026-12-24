module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCertified
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationVolume
import Mathlib.Tactic

/-! The certificate alone bounds the number of stored cells. Each owner contributes one mixed bridge. -/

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


open TieBookWrapper (volume)
open DisjointCoreCreate.Archive

theorem bridge_count (J : Inputs) (ok : J.Legal) :
    (initialBridges J.left J.right).1.length ≤ 16*(J.left.length + J.right.length) := by
  have each (xs : List SourceTag) (a : Option SourceTag) : (bridgesFrom a xs).length ≤ xs.length := by
    induction xs generalizing a with
    | nil => exact le_rfl
    | cons v xs ih =>
      specialize ih (some v)
      rw [bridgesFrom,List.length_append,List.length_cons]
      cases incoming a v <;> simp only [Option.map_none,Option.map_some,Option.toList_some,
        Option.toList_none,List.length_nil,List.length_cons] <;> omega
  have bound := initialBridges_linear J ok
  unfold initialBridges at bound ⊢
  dsimp only at bound ⊢
  exact (each _ _).trans ((Nat.le_add_left ..).trans bound)

theorem cert_capacity (c : Certificate τ J x) (pad : TieBookWrapper.Padded I J)
    (nest : ∃ a b, Rim.Nested J.left.toFinset J.right.toFinset a b) :
    DisjointCore.slots x.both ≤ 256*volume I := by
  have rows : ArchiveBound.Tilings x J τ := fun b => (c.directions b).archive
  have perm (b : Bool) : (History.plain x b).Perm (Archive.ordinary (x.archive b)) :=
    (x.serial_perm b).filter _
  have empty (s) (m : s ∈ x.both) (o : OwnerRec) (n : o ∈ s.owner) : s.inner = [] := by
    rcases List.mem_append.mp m with one|two
    · exact ((c.directions false).crossings _ one o n).1
    exact ((c.directions true).crossings _ two o n).1
  have len : (x.both.filterMap SiteData.owner).length ≤ 16*(J.left.length + J.right.length) := by
    rw [←List.length_map (f:=OwnerRec.edge τ),c.bridges.length_eq]
    exact bridge_count J pad.legal
  obtain ⟨a,b,nest⟩ := nest
  have left : DisjointCore.slots (History.plain x false) ≤ J.left.length + 6*(J.left.length+J.right.length) :=
    ArchiveBound.ordinary_size (rows false) pad.legal pad.general pad.apart
      (fun k mk => ((c.directions true).active k mk).2) (fun _ => nest.common)
  have gp : GeneralPosition (J.right.toFinset ∪ J.left.toFinset : Finset Point) := by
    rw [Finset.union_comm];exact pad.general
  have right : DisjointCore.slots (History.plain x true) ≤ J.right.length + 6*(J.right.length+J.left.length) :=
    ArchiveBound.ordinary_size (rows true) ⟨pad.legal.2,pad.legal.1⟩ gp pad.apart.symm
      (fun k mk => ((c.directions false).active k mk).2) (fun _ hi lo => (nest.common lo hi).symm)
  have add : DisjointCore.slots (Archive.ordinary x.both) =
      DisjointCore.slots (Archive.ordinary (x.archive false)) + DisjointCore.slots (Archive.ordinary (x.archive true)) := by
    simp [DisjointCore.slots,Archive.ordinary,Data.both];omega
  rw [Archive.accounting x.both empty,add,←ArchiveBound.slots_eq (perm false),←ArchiveBound.slots_eq (perm true)]
  have l : J.left.length = I.left.length+4 := pad.left
  have r : J.right.length = I.right.length+4 := pad.right
  unfold volume
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
