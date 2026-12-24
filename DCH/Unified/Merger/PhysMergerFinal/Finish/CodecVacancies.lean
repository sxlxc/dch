module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOccupants
import Mathlib.Tactic

/-! The blanking pass erases exactly the contact and source slots of the two incident bridges. The six certificate fields of each survivor are unchanged. -/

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

def vacancies (x : Data) (pivot : Loc) :=
  (DisjointCoreFront.owners x).filter fun o => decide (o ∉ incidentOwners x pivot)

theorem vacancy_iff : o ∈ vacancies x v ↔ o ∈ DisjointCoreFront.owners x ∧
    o ∉ incidentOwners x v := by simp [vacancies]

def eraseSlots (f : Fin 10 → Prop) (r : IncidentRec) : IncidentRec :=
  {r with
    contactLeft := if f 0 then none else r.contactLeft
    contactRight := if f 1 then none else r.contactRight
    sourceLeft := if f 2 then none else r.sourceLeft
    sourceRight := if f 3 then none else r.sourceRight}

theorem occupant_erased (f : Fin 10 → Prop) (r : IncidentRec) (j : Fin 4) :
    occupant (eraseSlots f r) j = if f (Fin.castAdd 6 j) then none else occupant r j := by
  fin_cases j <;> rfl

theorem record_erased {f : Fin 10 → Prop} {r : IncidentRec}
    (low : ∀ j, f j → j.val < 4) (rd : ∀ j, row j = if f j then .nil else incidentRow r j) :
    row = incidentRow (eraseSlots f r) := by
  funext j
  rw [rd]
  have field (i : Fin 10) (lt : ¬i.val < 4) : ¬f i := fun h => lt (low i h)
  fin_cases j
  · by_cases s : f 0 <;> simp [s,eraseSlots,incidentRow]
  · by_cases s : f 1 <;> simp [s,eraseSlots,incidentRow]
  · by_cases s : f 2 <;> simp [s,eraseSlots,incidentRow]
  · by_cases s : f 3 <;> simp [s,eraseSlots,incidentRow]
  all_goals rw [ite_eq_right (field _ (by decide))];rfl

theorem damage_mem (mo : o ∈ damageOwners x lo a.pivot hi) : o ∈ DisjointCoreFront.owners x := by
  simp only [damageOwners,incidentOwners,crossingOwners,bySource,byContact,
    Finset.mem_union,Finset.mem_filter,List.mem_toFinset] at mo
  tauto

include w
theorem Repaired.surviving (live : LiveGraph x root base outer tab₀)
    (snap : Crossing.Snapshot x lo a.pivot hi root ws)
    (mv : v ∈ x.all) (ne : v ≠ a.pivot) :
    Occupied (vacancies x a.pivot) v (eraseSlots
      (damageMask x a.pivot false tab₀ ws (tab₀ v).addr) (tab₀ v)) := by
  have ins := w.prepared.inside
  obtain ⟨_,_,span,_⟩ := w.prepared.model.span
  have mp : a.pivot ∈ x.all := inAll (b:=b) (v:=a.pivot) (by simp [span])
  have alive := mt (nodeInj live.graph mv mp).mp ne
  intro c i
  rw [occupant_erased]
  have old := occupied_iff.mpr (live.owners _ mv) c i
  split
  · rename_i hit
    obtain ⟨q,mq,k,eq,key⟩ := damaged_entry live snap mv hit
    obtain rfl : c = k := Fin.ext (congrArg (fun i : Fin 10 => i.val) eq)
    constructor
    · intro e;contradiction
    rintro ⟨o,mo,ref,_⟩
    obtain ⟨mem,safe⟩ := vacancy_iff.mp mo
    obtain rfl := finger_unique live.graph ins.layout.logical mem (damage_mem mq) (ref.trans key.symm)
    rw [ins.exact_damage] at mq
    exact (safe mq).elim
  rename_i free
  rw [old]
  constructor
  · rintro ⟨o,mo,ref,addr⟩
    refine ⟨o,vacancy_iff.mpr ⟨mo,?_⟩,ref,addr⟩
    intro hit
    have dam : o ∈ damageOwners x lo a.pivot hi := ins.exact_damage.symm ▸ hit
    have h : (finger o c).node ≠ a.pivot.node := by rwa [ref]
    have erase := snap.slots_clear (flip:=false) tab₀ dam c (.inr h)
    rw [←ref] at free
    exact free erase
  rintro ⟨o,mo,ref,addr⟩
  exact ⟨o,(vacancy_iff.mp mo).1,ref,addr⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
