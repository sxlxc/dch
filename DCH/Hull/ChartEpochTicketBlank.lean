module

public import DCH.Hull.ChartEpochTicketWiring
public import DCH.Hull.ChartEpochTicketReady
public import DCH.Hull.ChartEpochInitial
public import DCH.Hull.ChartEpochTicketFleet
import Mathlib.Tactic

/-! The very first insertion and every insertion after resetting the epoch start with the same empty rank state. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


namespace Bank

def blank (j : ℕ) : Config :=
  ⟨IntervalTree.Registry.Native.emptyDirectory,IntervalTree.Registry.Native.emptyExtra,
    ∅,fun _ => 0,TicketBook.empty.decode,TicketBook.empty.tag,.nil,j⟩

def dir : JoinDelete.Physical.Directory := ⟨fun _ => 0,fun _ => 0,fun _ => none⟩

variable (Z : Bank W) (hs : Merger.Spec ops rep φ C) (hp : Parametric.Heap V D)

def firstFleet : Buckets.Fleet := fun _ => ⟨0,Incremental.ResidentBase.emptyImage,0⟩

theorem firstFleet_assets (j : ℕ) : (blank j).assets firstFleet=0 := by
  simp [Config.assets,blank,ResidentFleet.assets]

theorem equipped_empty (j : ℕ) (regs : Fin K → Word)
    (level : Header.Level (regs W.header.level) j) (nil_ : ∀i,i≠W.header.level → regs i=.nil) :
    Z.Equipped (Tagged.init hs hp.toVerticalHeap j).ret ⟨regs,∅⟩ (blank j) firstFleet := by
  obtain ⟨v,addr,td,entry⟩ := empty_wiring hs hp.toVerticalHeap W j regs level nil_
  let u := Z.view ⟨regs,∅⟩
  have lev : Header.Level (u.reg 5) j := by
    change Header.Level (regs (Z.saved 5)) j
    rw [Z.level];exact level
  have cleared (i : Fin 39) (ne : i≠5) : u.reg i=.nil :=
    nil_ _ (Z.level ▸ Z.saved.injective.ne ne)
  have handles_ : handles (ports (desk u))=vacant (u.reg 5) := by
    funext i
    fin_cases i
    · rfl
    · exact cleared 10 (by decide)
    · exact cleared 12 (by decide)
    · exact cleared 13 (by decide)
    · exact cleared 14 (by decide)
    · exact cleared 25 (by decide)
  have old := Holds.initial (td:=td) (xs:=v.live) hs hp.toVerticalHeap j
    dir u (blank j) (fun _ => 0) lev handles_ (cleared 35 (by decide)) (cleared 37 (by decide))
    rfl rfl rfl rfl rfl
  have no (ref : Incidence.Ref) (live : ref∈(blank j).registry.nodes.live) : False :=
    Finset.notMem_empty _ live
  have joint : BucketMemory.Native.Joint (blank j).registry (blank j).extra
      (blank j).pages (blank j).page (blank j).point ∅
      (Tagged.init hs hp.toVerticalHeap j).ret.data.idx.db.links firstFleet :=
    ⟨old.ranks.stored.registry,old.ranks.stored.closed,
      ⟨fun _ hit => (no _ hit).elim,fun _ hit => (no _ hit).elim⟩,
      ⟨fun _ hit => (Finset.notMem_empty _ hit).elim,fun _ hit => (Finset.notMem_empty _ hit).elim⟩,
      by simp [ResidentFleet.region,blank],fun _ hit => (no _ hit).elim⟩
  exact ⟨v,addr,td,dir,_,[],_,_,_,_,none,_,_,entry,old,Protected.blank,joint,
    ⟨fun _ hit => (no _ hit).elim,fun _ hit => (no _ hit).elim⟩,
    BucketMemory.empty_valid hp.toVerticalHeap (blank j).point,fun _ _ ne => (ne rfl).elim,
    fun _ _ hit => Finset.notMem_empty _ (joint.live hit)⟩

theorem empty (j : ℕ) (regs : Fin K → Word)
    (level : Header.Level (regs W.header.level) j) (nil_ : ∀i,i≠W.header.level → regs i=.nil) :
    Z.Ready (Tagged.init hs hp.toVerticalHeap j).ret ⟨regs,∅⟩ :=
  (Z.equipped_empty hs hp j regs level nil_).ready

theorem start : Z.Ready (Tagged.init hs hp.toVerticalHeap 256).ret ⟨fun _ => .nil,∅⟩ :=
  Z.empty hs hp _ _ (.inl ⟨rfl,rfl⟩) (fun _ _ => rfl)

theorem reset (j : ℕ) :
    Z.Ready (Tagged.init hs hp.toVerticalHeap j).ret ⟨W.header.emptyRegs j,∅⟩ :=
  Z.empty hs hp _ _ (.inr (by simp [Header.emptyRegs]))
    (fun _ ne => by simp [Header.emptyRegs,ne])

end Bank

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
