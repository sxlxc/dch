module

public import DCH.Hull.ChartSlotPeelAnswerFinal
public import DCH.JoinDelete.ExtractorRouteAttachFlags
import Mathlib.Tactic

/-! Flags on unmounted trees are clear up to the two attachment sweeps. -/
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

open JoinDelete.Physical.ExtractorGate.Routed
variable {area : Rows 6} {last : ℕ → ℕ} {new_ : ExtractorMove.Mem}

namespace Answer
open Upward (reports)
open JoinDelete.ReplyPath (remaining)
variable {ps : List Point}

theorem sweep_blank (log : Cleanup.History hs ranks d node L H J S T bs)
    (base : Base H y) {f : Fin 9} (hf : f≠6)
    (prior : FingerTree.Code.read H y.base f=some .nil) :
    FingerTree.Code.read J y.base f=some .nil := by
  induction log with
  | nil => exact prior
  | erase del _ _ _ ih =>
    obtain ⟨_,_,_,_,delivery,_⟩ := del.issued
    exact ih (base_row delivery base) (Check.blank delivery base f hf prior)

theorem before_attach (h : Prepared hs ranks d node owner frame X Y l s H m mate u K area last bs)
    (tree : Mint.Tree hs ranks d H l node X)
    (third : Mint.Tree hs ranks d H r i B) :
    Site.Based d K (l.lines∪r.lines) (fun _ => []) ∧
    Site.Signals d K (l.lines∪r.lines) (fun _ => true) (fun _ => False) := by
  obtain ⟨_,_,_,_,_,_,res,_,stage,_⟩ := h.phases
  refine ⟨?_,?_⟩
  · intro q hq
    obtain ⟨base,stack⟩ := res.empty tree.family third.family (tree.ready third) q hq
    exact ⟨stage.changed.point _ base,stage.history _ _ stack⟩
  intro q hq
  obtain ⟨G,ext,_,log⟩ := res.issued
  have base : Base H ⟨0,d.base q,q⟩ := (Finset.mem_union.mp hq).elim
    (old_point tree.family) (old_point third.family)
  have empty := (Finset.mem_union.mp hq).elim (tree.empty q) (third.empty q)
  obtain ⟨v,rd,a,b⟩ := base
  have at_ : Base G ⟨0,d.base q,q⟩ := ⟨_,ext _ _ rd,a,b⟩
  have blank (f : Fin 9) (hf : f=3 ∨ f=4) :
      FingerTree.Code.read K (d.base q) f=some .nil :=
    stage.dark _ _ hf (sweep_blank log at_ (by rcases hf with rfl|rfl <;> decide)
      (Extends.read ext (empty f (by tauto))))
  exact ⟨blank 3 (.inl rfl),by
    simpa [JoinDelete.Physical.flag] using blank 4 (.inr rfl)⟩

theorem lit (change : Site.Lit H K Q) (before : Merger.Physical.Chain H 1 Q) :
    Meta H K := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
    rw [Finmap.mem_keys,Finmap.mem_iff,change,rd]
    split <;> exact ⟨_,rfl⟩
  · intro x base
    obtain ⟨v,rd,h,k⟩ := base
    by_cases yes : x.base∈Q.map Cell.base
    · refine ⟨Function.update v 4 (.ptr x.base),?_,h,k⟩
      rw [change,ite_eq_left yes,rd];rfl
    exact ⟨v,by rw [change,ite_eq_right yes,rd],h,k⟩
  intro i _ no
  rw [change,ite_eq_right]
  intro hi
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp hi
  exact no _ eq (Chain.hasPayload before hx).2
end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
