module

public import DCH.Hull.ChartSlotPeelLaunch
import Mathlib.Tactic

/-! Publishing two fresh levels preserves the residual families on the active controller heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

open LocatorStack (BatchFrame region)
open JoinDelete.Physical.ExtractorGate.Routed (Site)
variable {first second : Site} {U : Finset Point}

theorem base_off (ext : Extends H J) (hi : i∈H.keys)
    (away : ∀x : Cell,x.base=i → ¬Base H x) (point : Base J y) : i≠y.base := by
  intro e
  subst i
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
  obtain ⟨r,lk,h,k⟩ := point
  cases Option.some.inj ((ext _ _ rd).symm.trans lk)
  exact away _ rfl ⟨_,rd,h,k⟩

theorem after_publish (act : Site.Attached d H first second a i j S U A B (fun _ => []) b) :
    Meta H b.heap := by
  obtain ⟨L,low,_,high⟩ := act.changed
  have ext := act.setup.old
  refine ⟨?_,?_,?_⟩
  · rw [high.keys,low.keys]
    exact fun _ h => extends_mem ext h
  · intro x base
    obtain ⟨r,rd,u,v⟩ := base
    have old : Base a.heap x := ⟨_,ext _ _ rd,u,v⟩
    apply Merger.Physical.SharedHandle.base_copy old
    intro f hf
    exact (high.fields _ f (by omega) (by omega) (by omega)).trans
      (low.fields _ f (by omega) (by omega) (by omega))
  intro z hz away
  have l (x) (hx : x∈A) : z∉region (fun _ => []) x := by
    have off := base_off ext hz away (Chain.hasPayload act.setup.left.chain hx).2

    have miss : z≠x.addr := fun h => (act.setup.newA _ hx).2.2 (h ▸ hz)
    simp [region,off,miss]
  have r (x) (hx : x∈B) : z∉region (added (fun _ => []) A) x := by
    have off := base_off ext hz away (Chain.hasPayload act.setup.right.chain hx).2
    have miss : z≠x.addr := fun h => (act.setup.newB _ hx).2.2 (h ▸ hz)
    simp only [region,List.mem_cons,miss,off,false_or]
    unfold added
    split
    · rename_i exists_
      simp only [List.mem_singleton]
      exact fun h => (act.setup.newA _ (Classical.choose_spec exists_).1).2.2 (h ▸ hz)
    simp
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hz
  rw [rd]
  exact lookup_of_fields fun f => (high.outside _ r f).trans
    ((low.outside _ l f).trans (Option.map_eq_some_iff.mpr ⟨_,ext _ _ rd,rfl⟩))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
