module

public import DCH.Hull.ChartEpochTicketInitial
import Mathlib.Tactic

/-! Execute the first insertion prefix after initialization or an epoch reset, using no preallocated vertex or comparison record. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)
/-- Register contents shared by initial startup and a new empty epoch. -/
structure Cold (s : Work 105) (j : ℕ) : Prop where
  level : Header.Level (s.extra wires.header.level) j
  empty : ∀i,i≠wires.header.level → s.extra i=.nil

theorem Cold.start (regs : ∀i,s.extra i=.nil) : Cold s 256 :=
  ⟨Or.inl ⟨rfl,regs _⟩,fun i _ => regs i⟩

theorem Cold.reset (regs : s.extra=wires.header.emptyRegs j) : Cold s j := by
  refine ⟨Or.inr ?_,?_⟩
  · simp [regs,Header.emptyRegs]
  · intro i ne
    simp [regs,Header.emptyRegs,ne]

theorem empty_cost (j : ℕ) : (Bank.blank j).potential Bank.firstFleet emptyIndex=0 := by
  rw [Config.potential,Bank.firstFleet_assets]
  have heads : (Bank.blank j).heads=∅ := by
    ext u
    simp only [Config.mem_heads]
    exact ⟨fun hx => (Finset.notMem_empty (Incidence.Ref.head u) hx).elim,
      fun hx => (Finset.notMem_empty u hx).elim⟩
  simp [heads,BucketMemory.bad]

theorem first_space (reg_ : Registered bank a emptyIndex cs ⟨s.extra,h⟩ c f A) (empty : c.pages=∅) :
    c.space h f=h.keys.card := by
  rw [occupancy (db:=emptyIndex.db) reg_.joint,empty]
  simp [ResidentFleet.region,BucketMemory.Native.capacity,ResidentCommands.capacity]

theorem first_room {n : ℕ} (eq : s.heap=k ∪ frame) (dis : k.Disjoint frame)
    (bound : s.size≤frame.keys.card+n) : k.keys.card≤n := by
  unfold Store.size at bound
  have apart : Disjoint k.keys frame.keys := Finset.disjoint_left.mpr (fun {_} hit => dis _ hit)
  rw [eq,Finmap.keys_union,Finset.card_union_of_disjoint apart] at bound
  omega

set_option maxRecDepth 4096 in
theorem Cold.begin_with (hs : Merger.Spec ops rep φ C) (cold : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p)
    {src₀ dst₀ : Shape j} (room fresh)
    (empty : ∀d db m H,src₀ d db m H)
    (carry : Carries (startState hs j) p big room fresh src₀ dst₀) :
      let a := startState hs j
      let b := (a.add p big room fresh).ret
      let plan := emitAdd a p big room fresh
      ∃r after d fb,(handoff wires.add bank.insert).Runs s r
        ((Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591) (s.size+334*plan.primary+38) ∧
        r.heap=after ∪ s.heap ∧ after.Disjoint s.heap ∧
        Prepared b emptyIndex plan.journal.ret r after d Bank.firstFleet (initialRows fb) ∧
        Buffered bank b emptyIndex plan.journal.ret ⟨r.extra,after⟩ d Bank.firstFleet {} (BlockImage.satisfies dst₀) ∧
        LocalIndex d after Bank.firstFleet emptyIndex (r.extra (operand 105 2)) (initialRows fb) ∧
        d.pages=∅ ∧ d.root=.nil ∧ r.extra (operand 105 2)=.nil ∧ d.space after Bank.firstFleet≤334*plan.primary+38 ∧
        d.potential Bank.firstFleet emptyIndex=0 := by
  have prior : bank.Staged (startState hs j) ⟨s.extra,∅⟩ (Bank.blank j) Bank.firstFleet none {}
      (BlockImage.satisfies src₀) := by
    obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,layout,fixed,held⟩ :=
      bank.equipped_empty hs baseHeap j s.extra cold.level cold.empty
    exact ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,layout,fixed,held,empty ..⟩
  have eq : s.heap=(∅ : Rows 6) ∪ s.heap := by simp
  obtain ⟨r,after,d,go,heap,sep,image,update,kept⟩ := prior.add_with eq
    (by intro i hi;obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi;simp at rd) p big room fresh arg carry
  have root : d.root=.nil := update.root
  have pages : d.pages=∅ := update.pages
  obtain ⟨fb,current,valid⟩ := fallback image.original.forget
  have index := first_index current valid pages root
  have nil_ (i : Fin 7) : r.extra (operand 105 i)=.nil :=
    (protected_operands kept i).trans (cold.empty _ (JournalAdapter.separated i (Fin.natAdd 39 (5 : Fin 66))))
  rw [←nil_ 2] at index
  refine ⟨r,after,d,fb,go,heap,sep,index.prepare current ((nil_ 1).trans root.symm),
    image,index,pages,root,nil_ 2,?_,(same_potential update _).trans (empty_cost j)⟩
  rw [first_space current pages]
  apply first_room heap sep
  rw [←Nat.add_assoc s.heap.keys.card _ 38]
  exact go.output_size

set_option maxRecDepth 4096 in
theorem Cold.begin_add (hs : Merger.Spec ops rep φ C) (cold : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p) :
    let a := startState hs j
    ∃room fresh,
      let b := (a.add p big room fresh).ret
      let plan := emitAdd a p big room fresh
      ∃r after d fb,(handoff wires.add bank.insert).Runs s r
        ((Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591) (s.size+334*plan.primary+38) ∧
        r.heap=after ∪ s.heap ∧ after.Disjoint s.heap ∧
        Prepared b emptyIndex plan.journal.ret r after d Bank.firstFleet (initialRows fb) ∧
        Buffered bank b emptyIndex plan.journal.ret ⟨r.extra,after⟩ d Bank.firstFleet {} ∧
        LocalIndex d after Bank.firstFleet emptyIndex (r.extra (operand 105 2)) (initialRows fb) ∧
        d.pages=∅ ∧ d.root=.nil ∧ r.extra (operand 105 2)=.nil ∧ d.space after Bank.firstFleet≤334*plan.primary+38 ∧
        d.potential Bank.firstFleet emptyIndex=0 :=
  by
  let a := startState hs j
  have room : a.data.count+1≤2^(j+1) := Nat.one_le_pow _ _ (by decide)
  have fresh : p∉a.data.live := Finset.notMem_empty _
  obtain ⟨r,after,d,fb,go,heap,sep,prepared,cmds,tail⟩ :=
    cold.begin_with hs p big arg room fresh (fun _ _ _ _ => trivial) (carries_any a p big room fresh)
  exact ⟨room,fresh,r,after,d,fb,go,heap,sep,prepared,cmds.forget,tail⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
