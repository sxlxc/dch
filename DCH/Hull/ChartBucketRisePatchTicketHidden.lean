module

public import DCH.Hull.ChartSlotArchiveDispatch
public import DCH.Hull.ChartBucketRisePatchTicketMask
public import DCH.Hull.ChartSlotGroveHiddenTicket
import Mathlib.Tactic

/-! Even the hidden branch allocates its command outside the packed primary. Retain that location guarantee through clearing the archive mark and restoring the rank directory. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}
  {past : Grove.Archived rep j} {L : Finset Point} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}


namespace Owner

set_option maxRecDepth 4096 in
theorem hidden_fixed (s : Desk) (lay : Layout book w frame s)
    (rel : Release w (s.reg 25)) (at_ : Origin c g frame p)
    (ptr : s.reg 33=incidence c p) (active : c.line (c.tag p))
    (mem : g p∈book) (fb : Fallback) (packed_ : Packed H w mate) :
    ∃t k next,hidden.Runs s t 40 (s.size+1) ∧ t.heap=k ∪ (next ∪ frame) ∧
      k.Disjoint (next ∪ frame) ∧ Stamp g p .nil book next ∧ Preserves w k ∧ Release k (t.reg 25) ∧
      handles (ports t)=Function.update (handles (ports s)) 5 (t.reg 25) ∧
      t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      ReadyQueue c (fixedRows H k mate) fb (t.reg 19) [.erase (c.tag p)] := by
  obtain ⟨row,rd,key⟩ := at_
  obtain ⟨o,hq⟩ := Finmap.mem_iff.mp mem
  let next := book.insert (g p) (Function.update o 2 .nil)
  let x : Desk := ⟨((s.put 32 (.ptr (g p))).put 34 .nil).reg,next ∪ (w ∪ frame)⟩
  have edit : Stamp g p .nil book next := ⟨_,hq,rfl⟩
  have post : Layout next w frame x := ⟨rfl,edit.rewrite.away lay.apart,lay.dis⟩
  have ev : clearOrigin.exec s=some x := by
    simp [clearOrigin,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,incidence,
      lay.resident rd,key,lay.lookup hq,x,next,←Finmap.insert_union,←lay.heap]
  obtain ⟨heap,split_,dis⟩ := post.assemble
  obtain ⟨run,size⟩ := clearOrigin.sound 0 ev
  obtain ⟨t,k,body,union,apart,ext,release,same,top,bot,queue⟩ :=
    retireTicket_masked x c fb p heap split_ rel ptr active (packed_live packed_)
  have addr : handles (ports x)=handles (ports s) := by funext i;fin_cases i <;> rfl
  rw [addr] at same
  exact ⟨t,k,next,(Routine.seq_runs 0 run body).mono (by decide) (by omega),union,apart,edit,
    ext,release,same,top,bot,queue⟩

open IntervalTree
variable {archive : Rows 6}

set_option maxRecDepth 4096 in
theorem removeWith_hidden_fixed (seen : Code37) (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (lay : Layout book w frame s) (at_ : Origin c g frame p) (mem : g p∈book)
    (cards : ∀q∈v.data.live,Paired c H w mate d q)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap) (fb : Fallback)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (miss : ¬ Visible v p live) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t k next,(removeWith hidden seen).Runs s t 48 (s.size+1) ∧
      Waiting b d db ids (handles (ports t)) m k H mate ∧ t.heap=k ∪ (next ∪ frame) ∧
      k.Disjoint (next ∪ frame) ∧ Stamp g p .nil book next ∧
      Preserves w k ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      (∀q∈b.data.live,Paired c H k mate d q) ∧ ReadyQueue c (fixedRows H k mate) fb (t.reg 19) job.journal.ret := by
  let a := unpacked s (ownerAt c v p)
  have active := (cards _ live).active
  have waiting := wait
  obtain ⟨_,_,occupied⟩ := waiting
  obtain ⟨t,k,next,run,union,apart,edit,ext,rel,same,top,bot,queue⟩ :=
    hidden_fixed a ⟨lay.heap,lay.apart,lay.dis⟩ wait.release at_ arg active mem fb occupied.start.data.heap
  have full := eraseEntry_runs v p live s stored reads arg active (congrFun tag p)
    hidden (mainBranch seen) (t:=t) (time:=40) (peak:=s.size+1) (by rw [ite_eq_right miss];exact run)
  have stable : handles (ports a)=handles (ports s) := by funext i;fin_cases i <;> rfl
  rw [stable] at same
  refine ⟨t,k,next,full.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),
    same.symm ▸ (wait.hidden p big live miss).more ext rel,union,apart,edit,ext,top,bot,?_,?_⟩
  · intro q hq
    rw [erased_live] at hq
    exact (cards _ (Finset.mem_erase.mp hq).2).more ext
  · rw [hidden_journal _ _ _ _ miss]
    rw [tag] at queue
    exact queue

end Owner

set_option maxRecDepth 4096 in
theorem registeredStampedHidden_fixed (v : Tagged hs hp j) (p : Point) (big live)
    (high : Routine 37 6)
    (old : Holds c v d db ids s m w H mate r book g td xs)
    (one : TicketTree.Unique td v.book) (mem : a∈td.ids) (coord : td.coord a=p)
    (ptr : s.reg 38=.ptr a) (miss : ¬Visible v p live) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t fb z frame next,(registeredWith Owner.hidden high).Runs s t 52 (s.size+1) ∧ t.reg 37=s.reg 37 ∧
      r=some fb ∧ Layout c b d db ids (desk t) m z H mate (some fb) ∧
      s.heap=w ∪ (book ∪ frame) ∧ w.Disjoint (book ∪ frame) ∧ book.Disjoint frame ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ Stamp g p .nil book next ∧
      Preserves w z ∧ ReadyQueue c (fixedRows H z mate) fb (t.reg 19) job.journal.ret ∧
      Owner.Pins b db g next m H d := by
  obtain ⟨fb,rfl⟩ := old.cuts live
  obtain ⟨u,start,same,count,layout,handle⟩ := old.follow_runs one mem coord ptr live
  have prior := old.ranks
  obtain ⟨frame,heap,split_,dis⟩ := Lines.partition prior.read prior.cells.kept prior.apart
  obtain ⟨stored,read⟩ := Lines.project prior.stored heap prior.off prior.cells.apart
  have origin : Owner.Origin c g frame p := by
    obtain ⟨active,⟨row,rd,back,_⟩,_⟩ := prior.cells.all_ p (live_tickets v p live)
    rw [Owner.Origin,prior.tag]
    exact ⟨row,(read _ (loc_mem _ active none)).trans rd,back⟩
  have keep : Preserves frame (desk u).heap := by
    change Preserves frame u.heap
    rw [same];exact preserves_frame heap split_ dis
  obtain ⟨l,z,next,run,wait,post,apart,edit,ext,top,bot,cards,queue⟩ :=
    Owner.removeWith_hidden_fixed high v p big live (desk u) layout.ranks
      (Owner.Layout.opened (same.trans heap) split_ dis) origin
      (prior.cells.all_ _ (live_tickets v p live)).live layout.points stored.registry keep fb handle prior.tag miss
  have safe : Spared H w mate H z mate := ⟨(outside_more ext H mate).spare⟩
  obtain ⟨h,fixed,cuts⟩ := layout.cuts
  have ok : Layout c (v.erase p big live).ret d db ids l m z H mate (some fb) :=
    ⟨wait,⟨h,fixed.kept safe,cuts.change top bot⟩,cards⟩
  let t : Bench := l.extend (u.extra (R:=37) (K:=2))
  have bank := (Owner.removeWith Owner.hidden high).bank_runs (u.extra (R:=37) (K:=2)) run
  unfold desk at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 start bank
  have restored : desk t=l := Store.base_extend _ _
  refine ⟨t,fb,z,frame,next,full.mono (by omega) ?_,?_,rfl,restored.symm ▸ ok,heap,split_,dis,
    post,apart,edit,ext,queue,edit.pins (prior.old.hidden p big live miss)⟩
  · have size := start.output_size
    change max s.size (u.size+1)≤_
    omega
  · change t.extra (R:=37) (K:=2) 0=_
    change t.reg (Fin.natAdd 37 (0 : Fin 2))=_
    simp only [t,Store.extend,Fin.addCases_right]
    exact count

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
