module

public import DCH.Hull.ChartSlotPeelGateRun
import Mathlib.Tactic

/-! Route one actual visible erasure through extraction when the remainder has any shape. -/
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

open Lift (Host Raw Start)
variable {z z' : Lift.Host 24} {base slot : ℕ}
open JoinDelete (chain_length needsExtraction)
open JoinDelete.Physical.ExtractorGate (Counts)
namespace Check

variable {src dst : Lift.Raw 24}

variable {src_ dst_ : Lift.Host 16}
open Prepare.Operand.Index (join_growing join_runs)
local notation "indexJoin" => Prepare.Operand.Index.join

def erase : Descent.Program := .seq 0 roundPacket gate

theorem keep_nil (delivery : Shipment hs ranks d p H node x S n s t J xs work)
    (tree : Mint.Tree hs ranks d H r i B) {q : Point} (hq : q∈r.lines) :
    FingerTree.Code.read J (d.base q) 5=some .nil := by
  have base : Base H ⟨0,d.base q,q⟩ := old_point tree.family hq
  have old : LocatorStack.Stack H (d.base q) [] :=
    ⟨⟨tree.nil _ hq,trivial⟩,trivial,by simp,by simp⟩
  exact (empty_saved delivery base old).down.1

theorem blank (delivery : Shipment hs ranks d p H node x S n s t J xs work)
    (base : Base H y) (f : Fin 9) (hf : f≠6)
    (rd : FingerTree.Code.read H y.base f=some .nil) :
    FingerTree.Code.read J y.base f=some .nil := by
  obtain ⟨_,_,_,path,more,_⟩ := delivery.stage
  obtain ⟨_,_,_,_,_,_,bottom,sent,_,_⟩ := path.path
  obtain ⟨_,_,walk,g,image,fixed⟩ := sent.trace
  have clean := walk.sound (Prepare.Sound.initial bottom)
  have seen := (clean.stay _ (read_live rd) (base_quiet base) f (.inl hf)).trans rd
  have here := Lift.renamed_read image seen
  rw [fixed _ (bottom.keys (read_live rd))] at here
  exact Extends.read more here

theorem keep_blank (delivery : Shipment hs ranks d p H node x S n s t J xs work)
    (tree : Mint.Tree hs ranks d H r i B) {q : Point} (hq : q∈r.lines) :
    ∀f : Fin 9,f=3 ∨ f=4 ∨ f=5 → FingerTree.Code.read J (d.base q) f=some .nil :=
  fun f hf => blank delivery (old_point tree.family hq) f
    (by rcases hf with rfl|rfl|rfl <;> decide) (tree.empty _ hq f hf)

theorem lower (tree : Mint.Tree hs ranks d H l node X)
    (third : Mint.Tree hs ranks d H r i B) (sep : Disjoint r.lines l.lines)
    (joined : 1<l.weight) (ok : Descent.Ready s H mate m frame)
    (closed : Lift.Closed H)
    (hx : x∈X) (pt : x.point=p)
    (arg : s.reg 0=.ptr (d.base p)) (slot_ : s.reg 2=.ptr x.addr) :
    let z := ((BlockState.primary hs).erase l p).ret
    ∃t J k next n xs work A,
      roundPacket.Runs s t work (s.size+14*Upward.reports p xs+2*(packet l.lines p).length) ∧
      Shipment hs ranks d p H node x l.lines n s t J xs work ∧
      Kept H m mate J k next ∧ Descent.Ready t J next k frame ∧ Lift.Closed J ∧
      Mint.Tree hs ranks d J z node A ∧ Mint.Tree hs ranks d J r i B ∧

      z.lines=l.lines.erase p ∧ z.weight=l.weight ∧ 1<z.weight ∧ Disjoint r.lines z.lines ∧
      (∀y∈X,y.point≠p → y∈A) ∧
      (∃L,Extends L J ∧ Upward.External d L J (packet l.lines p) (t.reg 2)) ∧
      2^xs.length=l.weight := by
  let z := ((BlockState.primary hs).erase l p).ret
  obtain ⟨n,t,k,J,next,xs,time,A,run,ready,kept,closed_,receipt,post,high,remains,_,_,_,depth,_⟩ :=
    Prepare.Operand.Index.nested_runs tree.family joined hx pt ok closed arg slot_
  have hit : p∈l.lines := pt ▸ Prepare.in_hull tree.family.current.hull hx
  have ids : z.lines=l.lines.erase p := (BlockState.primary hs).erase_set _ _ hit
  change roundPacket.Runs s t time (s.size+14*Upward.reports p xs+
    2*(JoinDelete.newlyVisible l.lines z.lines).length) at run
  rw [ids] at run
  have sub : z.lines⊆l.lines := ids.symm ▸ Finset.erase_subset ..
  exact ⟨t,J,k,next,n,xs,time,A,run,receipt,kept,ready,closed_,
    ⟨post,fun _ h => keep_blank receipt tree (sub h)⟩,
    ⟨receipt.other_family third.family sep,fun _ h => keep_blank receipt third h⟩,ids,
    (BlockState.eraseCall hs _ _).property.weight,high,sep.mono_right sub,
    remains,receipt.report,depth⟩

theorem erase_runs (tree : Mint.Tree hs ranks d H l node X)
    (third : Mint.Tree hs ranks d H r i B) (sep : Disjoint r.lines l.lines)
    (joined : 1<l.weight) (ok : Descent.Ready s H mate m frame)
    (closed : Lift.Closed H)

    (hx : x∈X) (pt : x.point=p)
    (arg : s.reg 0=.ptr (d.base p)) (slot_ : s.reg 2=.ptr x.addr)
    (live : (l.lines.erase p).Nonempty) :
    let z := ((BlockState.primary hs).erase l p).ret
    ∃t J k next n xs work A u K area last Y owner bs,
      roundPacket.Runs s t work (s.size+14*Upward.reports p xs+2*(packet l.lines p).length) ∧
      Shipment hs ranks d p H node x l.lines n s t J xs work ∧
      2^xs.length=l.weight ∧ z.lines=l.lines.erase p ∧
      (∀y∈X,y.point≠p → y∈A) ∧
      (∃L,Extends L J ∧ Upward.External d L J (packet l.lines p) (t.reg 2)) ∧
      Mint.Tree hs ranks d J z node A ∧
      Completed hs ranks d node i frame z r A B t J k next u K area last Y owner bs ∧
      Kept H m mate K area last ∧
      erase.Runs s u (work+time A bs+23)
        (s.size+14*Upward.reports p xs+2*(packet l.lines p).length+peak A bs) := by
  obtain ⟨t,J,k,next,n,xs,work,A,run,delivery,kept,ready,closed_,post,other,ids,
    _,high,dis,remains,reply,depth⟩ :=
    lower tree third sep joined ok closed hx pt arg slot_
  obtain ⟨u,K,area,last,Y,owner,bs,done_⟩ :=
    refresh post other dis high ready closed_ delivery.output.header (ids.symm ▸ live)

  refine ⟨t,J,k,next,n,xs,work,A,u,K,area,last,Y,owner,bs,run,delivery,depth,ids,
    remains,reply,post,done_,?_⟩
  obtain ⟨_,_,_,_,prepared,exec,_⟩ := done_
  have out := run.output_size
  exact ⟨kept.trans prepared.kept,(Routine.seq_runs 0 run exec).mono (by omega) (by omega)⟩

end Check

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
