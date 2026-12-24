module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStock
import Mathlib.Tactic

/-! Each owner occupies exactly four reverse slots, distinguished by their field numbers. -/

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


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

def finger (o : OwnerRec) (col : Fin 4) : Loc :=
  ![o.left,o.right,o.leftSrc,o.rightSrc] col

def occupant (r : IncidentRec) (col : Fin 4) : Option ℕ :=
  ![r.contactLeft,r.contactRight,r.sourceLeft,r.sourceRight] col

def Occupied (os : List OwnerRec) (v : Loc) (idx : IncidentRec) :=
  ∀ (c : Fin 4) i, occupant idx c = some i ↔ ∃ o ∈ os, finger o c = v ∧ o.addr = i

theorem occupied_iff : Occupied (DisjointCoreFront.owners x) v idx ↔ OwnerSlots x v idx := by
  have eq (c : Fin 4) : (occupant idx c).toFinset =
      ((DisjointCoreFront.owners x).toFinset.filter fun o => finger o c = v).image OwnerRec.addr ↔
      ∀ i, occupant idx c = some i ↔ ∃ o ∈ DisjointCoreFront.owners x, finger o c = v ∧ o.addr = i := by
    rw [Finset.ext_iff]
    simp only [Option.mem_toFinset,Option.mem_def,Finset.mem_image,Finset.mem_filter,List.mem_toFinset,
      and_assoc]
  unfold Occupied
  simp only [←eq]
  constructor
  · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
  intro h c
  fin_cases c
  · exact h.left
  · exact h.right
  · exact h.before
  exact h.after

theorem finger_mem (graph : Graph x root base) (mo : o ∈ DisjointCoreFront.owners x)
    (c : Fin 4) : finger o c ∈ x.all :=
  Crossing.Job.mem (d:=⟨0,c,false⟩) graph mo

theorem finger_unique (graph : Graph x root base) (logic : Logical x I K u)
    {q : OwnerRec} (mo : o ∈ DisjointCoreFront.owners x) (mq : q ∈ DisjointCoreFront.owners x)
    (eq : finger o col = finger q col) : o = q := by
  fin_cases col
  · exact owner_unique (d:=false) logic mo mq eq
  · exact owner_unique (d:=true) logic mo mq eq
  · exact owner_source_unique (d:=false) graph logic mo mq eq
  exact owner_source_unique (d:=true) graph logic mo mq eq

theorem damaged_entry (live : LiveGraph x root base outer tab)
    (snap : Crossing.Snapshot x lo a.pivot hi root ws)
    (mv : v ∈ x.all) (hit : damageMask x a.pivot false tab ws (tab v).addr j) :
    ∃ o ∈ damageOwners x lo a.pivot hi, ∃ c : Fin 4, j = Fin.castAdd 6 c ∧ finger o c = v := by
  obtain ⟨task,mt,z,mz,ptr,o,own,_,dest,rfl⟩ := hit
  have slot : task.slot ∈ Crossing.slots := by
    obtain ⟨k,mk,eq⟩ := List.mem_flatMap.mp mt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
    rcases eq with rfl|rfl|rfl|rfl|rfl|rfl <;> exact mk
  obtain ⟨z',mz',q,own',mo,eq⟩ := ownerSites_iff.mp
    ((snap.image _).mp (List.mem_map.mpr ⟨_,slot,ptr⟩))
  obtain rfl := WindowQueue.site_inj live.graph mz mz' eq
  cases Option.some.inj ((show z.owner = some o from own).symm.trans own')
  have member := Crossing.Job.mem (d:=task) live.graph
    (List.mem_filterMap.mpr ⟨_,mz,own⟩)
  cases e : task.jump
  · rw [Crossing.Job.dest,e] at dest
    exact ⟨o,mo,task.col,by simp [Crossing.Job.field,e],
      live.placed.inj _ (List.mem_toFinset.mpr member) _ (List.mem_toFinset.mpr mv) dest⟩
  rw [Crossing.Job.dest,e] at dest
  have pos : (task.vertex o).node = (tab v).addr := dest
  exact (live.placed.fresh _ (List.mem_toFinset.mpr mv)
    (pos ▸ lane_base live.view (node_key member))).elim

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
