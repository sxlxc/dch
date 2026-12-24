module

public import DCH.Hull.ChartSlotPeelAnswerPacked
import Mathlib.Tactic

/-! The same physical report produced on ascent is marked for transmission to the enclosing manager. -/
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

open Merger.Physical.SourceSplice (build_chain chain_fields)
open Merger.Physical.SharedHandle (base_copy)
open Prepare.Operand.Index
variable {bs : List Bill} {ps : List Point}
namespace Answer

open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem}

open Lift (Host Start window)
variable {h h' : Host 16} {G : Rows 9}

theorem back {q : Point} {f : Fin 9} (tree : Family hs ranks ∅ d J l node X)
    (hq : q∈l.lines) (ext : Extends J K)
    (eq : FingerTree.Code.read K (d.base q) f=some .nil) :
    FingerTree.Code.read J (d.base q) f=some .nil := by
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (tree.base hq)
  rw [FingerTree.Code.read,ext _ _ rd] at eq
  simpa only [FingerTree.Code.read,rd] using eq

open Upward (reports send_runs)

def report : Descent.Program := .seq 0 roundPacket call
theorem report_runs (tree : Mint.Tree hs ranks d H l node X)
    (third : Mint.Tree hs ranks d H r i B) (sep : Disjoint r.lines l.lines)
    (joined : 1<l.weight) (ok : Descent.Ready s H mate m frame)
    (closed : Lift.Closed H)
    (hx : x∈X) (pt : x.point=p)
    (arg : s.reg 0=.ptr (d.base p)) (slot_ : s.reg 2=.ptr x.addr) :
    let z := ((BlockState.primary hs).erase l p).ret
    ∃t J n xs work A v K area last,
      roundPacket.Runs s t work (s.size+14*reports p xs+2*(packet l.lines p).length) ∧
      Shipment hs ranks d p H node x l.lines n s t J xs work ∧
      report.Runs s v (work+126*(packet l.lines p).length+203)
        (s.size+14*reports p xs+2*(packet l.lines p).length) ∧
      Kept H m mate K area last ∧ Descent.Ready v K last area frame ∧ Lift.Closed K ∧
      Mint.Tree hs ranks d K z node A ∧ Mint.Tree hs ranks d K r i B ∧

      z.lines=l.lines.erase p ∧ z.weight=l.weight ∧ 1<z.weight ∧ Disjoint r.lines z.lines ∧
      (∀y∈X,y.point≠p → y∈A) ∧
      Held d K (packet l.lines p) (v.reg 2) ∧ v.reg 4=.ptr node ∧ v.reg 2=t.reg 2 ∧
      2^xs.length=l.weight := by
  let z := ((BlockState.primary hs).erase l p).ret
  obtain ⟨n,go,h⟩ := weighed tree.family hx pt
  cases n with
  | zero =>
    cases go with
    | stop _ _ weight => omega
  | succ n =>
    obtain ⟨t,a,L,b,xs,time,invoke,ok_,held,alive,res,recover⟩ :=
      recovery (Prepare.protection hs ranks d p) tree.family hx pt go.trail ok closed arg slot_
    obtain ⟨A,post⟩ := recover (terminalClosure hs ranks d p)
    have prior := res.other_family third.family sep
    obtain ⟨u,k,J,next,send_,after_,kept,closed_,win,nil_,same,ext,actual,size⟩ :=
      send_runs ok_ alive res.output res.clear
    have peak : u.size≤s.size+14*reports p xs+2*(packet l.lines p).length := by
      rw [size]
      exact Nat.add_le_add_right res.peak _
    let fee := time+56*(packet l.lines p).length+296
    have delivery : Shipment hs ranks d p H node x l.lines n s u J xs fee :=
      ⟨⟨t,L,time,res,ext,actual,rfl⟩,win,nil_,
        fun i hi => (same i hi).trans (res.saved i hi),peak⟩

    have hit : p∈l.lines := pt ▸ Prepare.in_hull tree.family.current.hull hx
    have ids : z.lines=l.lines.erase p := (BlockState.primary hs).erase_set _ _ hit
    have weight : z.weight=l.weight := (BlockState.eraseCall hs _ _).property.weight
    have sub : z.lines⊆l.lines := ids.symm ▸ Finset.erase_subset ..
    have left : Mint.Tree hs ranks d L z node A :=
      ⟨post,fun _ h f hf => back post h ext (Check.keep_blank delivery tree (sub h) f hf)⟩
    have right : Mint.Tree hs ranks d L r i B :=
      ⟨prior,fun _ h f hf => back prior h ext (Check.keep_blank delivery third h f hf)⟩
    have before : roundPacket.Runs s u fee
        (s.size+14*reports p xs+2*(packet l.lines p).length) :=
      (Routine.seq_runs 0 invoke send_).mono (by unfold fee; omega) (by omega)
    obtain ⟨v,w,K,last,marked,ready,keep,shut,still,_,saved,top,hd,_⟩ :=
      call_runs after_ closed_ win.header
        (read_live (post.extend ext).current.thread.forward.1) ext actual
    exact ⟨u,J,n,xs,fee,A,v,K,w,last,before,delivery,
      (Routine.seq_runs 0 before marked).mono (by omega) (by omega),
      (held.trans kept).trans keep,ready,shut,left.more still,right.more still,
      ids,weight,weight.symm ▸ joined,sep.mono_right sub,
      delivery.retain X tree.family.current.thread A (post.extend ext).current.thread,
      saved,top,hd,by rw [delivery.bound.1,go.weight]⟩
end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
