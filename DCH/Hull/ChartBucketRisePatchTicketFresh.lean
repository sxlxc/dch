module

public import DCH.Hull.ChartBucketRisePatchTicketMask
import Mathlib.Tactic

/-! Transport rank-zero deletion through the actual branch while retaining read access to both packet headers outside all packed records. -/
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

variable {J K : Rows 9} {k z : Rows 6}

open Grove
variable {fb : Fallback} {past : Archived rep j}

set_option maxRecDepth 4096 in
theorem leaf_fixed (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (pins : Pins v db g book m H d)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (bottom : rankZero v p live) (prior : ArchivedForest v past d db m H) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t k z K mate',leaf.Runs s t 119 (s.size+5) ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Lift.Layout c b d db ids t k z K mate' (some fb) ∧ Kept H w mate K z mate' ∧
      ReadyQueue c (fixedRows K z mate') fb (t.reg 19) job.journal.ret ∧ Pins b db g book k K d ∧ ArchivedForest b (retireArchive v past p big live) d db k K := by
  obtain ⟨u,k,y,K,mate',step_,split_,sep,wait,named,covered,held,_,loc,same⟩ :=
    clear_forest v p big live s ok.ranks pins eq dis ptr bottom prior
  have waiting := wait
  obtain ⟨_,_,occupied⟩ := waiting
  obtain ⟨t,z,run,heap,apart,ext,rel,regs,top,bot,queue⟩ :=
    leafPackets_masked u split_ sep wait.release ((same 33 (by decide)).trans arg)
      (ok.points _ live).active fb (packed_live occupied.start.data.heap)
  obtain ⟨h,fixed,cuts⟩ := ok.cuts
  have protected_ : Spared H w mate K z mate' := Spared.more ⟨held.spare⟩ ext
  have cap := step_.output_size
  refine ⟨t,k,z,K,mate',(Routine.seq_runs 0 step_ run).mono le_rfl (by omega),
    heap,apart,⟨regs.symm ▸ wait.more ext rel,
      ⟨h,fixed.kept protected_,cuts.change (top.trans (same 35 (by decide)))
        (bot.trans (same 36 (by decide)))⟩,?_⟩,held.trans (outside_more ext _ _),?_,named,covered⟩
  · intro q hq
    rw [erased_live] at hq
    have old := ok.points _ (Finset.mem_erase.mp hq).2
    exact (old.grow held (loc _ old.1) rfl).more ext
  · rw [bottom_journal _ _ _ _ bottom]
    rw [tag] at queue;exact queue

open IntervalTree.BucketMemory.Native.Historical (Preserves)
variable {archive : Rows 6}

set_option maxRecDepth 4096 in
theorem dispatchBottom_fixed {past : Grove.Archived rep j} (v : Tagged hs hp j) (p : Point) (big live)
    (miss high : Routine 37 6)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (bottom : rankZero v p live) (prior : Grove.ArchivedForest v past d db m H) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t k z K mate', (removeWith miss high).Runs s t (8*j+143) (s.size+5) ∧
      Lift.Layout c b d db ids t k z K mate' (some fb) ∧
      t.heap=z ∪ (book ∪ frame) ∧ z.Disjoint (book ∪ frame) ∧
      Kept H w mate K z mate' ∧ ReadyQueue c (fixedRows K z mate') fb (t.reg 19) job.journal.ret ∧
      Pins b db g book k K d ∧ Grove.ArchivedForest b (retireArchive v past p big live) d db k K := by
  obtain ⟨_,_,state⟩ := ok.ranks
  have seen := bottom_visible v p live bottom
  let u := unpacked s (ownerAt c v p)
  have layout_ : Lift.Layout c v d db ids u m w H mate (some fb) := marked_layout ok
  have lay : Layout book w frame u := Layout.opened eq dis apart
  obtain ⟨x,run,hold,ptr,test_⟩ := probe_runs v p live big u layout_.ranks lay (old.position state)
    origin arg seen
  have size : x.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
  have handle : x.reg 33=incidence c p := (hold.same 33 (by decide) (by decide)).trans arg
  obtain ⟨t,k,z,K,mate',call,heap,free,result,spare,queue,links,trees⟩ :=
    leaf_fixed v p big live x (hold.reuse layout_) old (hold.heap.trans eq) dis ptr handle tag bottom prior
  have yes : atZero.target x=some true := test_.trans (by simp [bottom])
  have entry := Routine.branch_runs (Q:=high) yes call
  have code := Routine.seq_runs 0 run entry
  have full := eraseEntry_runs v p live s stored reads arg (ok.points _ live).active
    (congrFun tag p) miss (mainBranch high)
    (t:=t) (time:=8*j+135) (peak:=s.size+5) (by
      rw [ite_eq_left seen]
      exact code.mono (by omega) (by change max s.size (max x.size (x.size+5))≤_;omega))
  exact ⟨t,k,z,K,mate',full.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),
    result,heap,free,spare,queue,links,trees⟩

end Owner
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

set_option maxRecDepth 4096 in
theorem registeredBottom_fixed {past : Grove.Archived rep j} (v : Tagged hs hp j) (p : Point) (big live)
    (miss high : Routine 37 6)
    (old : Holds c v d db ids s m w H mate r book g td xs)
    (one : TicketTree.Unique td v.book) (mem : a∈td.ids) (coord : td.coord a=p)
    (ptr : s.reg 38=.ptr a) (bottom : Owner.rankZero v p live) (forest : Grove.ArchivedForest v past d db m H) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t fb k z K mate' frame,(registeredWith miss high).Runs s t (8*j+147) (s.size+5) ∧ t.reg 37=s.reg 37 ∧
      r=some fb ∧ Layout c b d db ids (desk t) k z K mate' (some fb) ∧
      s.heap=w ∪ (book ∪ frame) ∧ w.Disjoint (book ∪ frame) ∧ book.Disjoint frame ∧
      t.heap=z ∪ (book ∪ frame) ∧ z.Disjoint (book ∪ frame) ∧
      Kept H w mate K z mate' ∧ ReadyQueue c (fixedRows K z mate') fb (t.reg 19) job.journal.ret ∧
      Owner.Pins b db g book k K d ∧ Grove.ArchivedForest b (Owner.retireArchive v past p big live) d db k K := by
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
  obtain ⟨l,k,z,K,mate',run,ok,post,apart,spare,queue,pins,trees⟩ :=
    Owner.dispatchBottom_fixed v p big live miss high (desk u) layout
      (same.trans heap) split_ dis prior.old origin stored.registry keep handle prior.tag bottom forest
  let t : Bench := l.extend (u.extra (R:=37) (K:=2))
  have bank := (Owner.removeWith miss high).bank_runs (u.extra (R:=37) (K:=2)) run
  unfold desk at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 start bank
  have restored : desk t=l := Store.base_extend _ _
  refine ⟨t,fb,k,z,K,mate',frame,full.mono (by omega) ?_,?_,rfl,restored.symm ▸ ok,heap,split_,dis,
    post,apart,spare,queue,pins,trees⟩
  · have size := start.output_size
    change max s.size (u.size+5)≤_
    omega
  · change t.extra (R:=37) (K:=2) 0=_
    change t.reg (Fin.natAdd 37 (0 : Fin 2))=_
    simp only [t,Store.extend,Fin.addCases_right]
    exact count

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
