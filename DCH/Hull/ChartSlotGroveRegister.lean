module

public import DCH.Hull.ChartSlotGroveLaunch
public import DCH.Hull.ChartSlotOwnerPinSoloRegistered
import Mathlib.Tactic

/-! Reach the join descent from a registered ticket, saving the old ordered output and its cells. -/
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

def Owner.removeWith (miss high : Code37) := eraseEntry miss (mainBranch high)

def registeredWith (miss high : Code37) : Buckets.Lines.Code39 :=
  .seq 0 (follow.code 0) ((Owner.removeWith miss high).bank 2)

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {td : TicketTree.Directory} {links : Buckets.Lines.Links} {fo : Option FallbackRow}
  {ks : List ℕ} {a₀ : ℕ} {u x : Bench}


variable {fb : Fallback} {k : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}

private theorem peak {x y u n : ℕ} (le : x≤u) (eq : y=x) :
    max u (max x (max x (max y (y+n))))≤u+n := by omega

/-- A continuation placed inside the positive-rank arm pays just the jump
and its own trace. Leaf and hidden dispatch do not enter that arm. -/
def ContinueRoute (u t : Bench) (n peak : ℕ) :=
  ∀(miss body : Code37) (dst : Desk) (w cap : ℕ),body.Runs (desk t) dst w cap →
    (registeredWith miss (.seq 0 routeTree body)).Runs u
      (dst.extend (t.extra (R:=37) (K:=2))) (n+1+w) (max peak cap)

set_option maxRecDepth 4096 in
theorem registeredRoute_runs (v : Tagged hs hp j) (p : Point) (big live)
    (old : Holds c v d db ids u m w H mate fo book g td ks)
    (one : TicketTree.Unique td v.book) (mem : a₀∈td.ids) (coord : td.coord a₀=p)
    (ptr : u.reg 38=.ptr a₀) (seen : Visible v p live) (bottom : ¬rankZero v p live)
    {evidence : Prop} (cover : evidence) :
    let n := (Solo.prior v p live).length
    ∃t k frame fb,(registeredChoice routeTree).Runs u t (8*j+35*n+95) (u.size+n) ∧
      ContinueRoute u t (8*j+35*n+95) (u.size+n) ∧
      t.reg 37=u.reg 37 ∧ fo=some fb ∧ u.heap=w ∪ (book ∪ frame) ∧
      w.Disjoint (book ∪ frame) ∧
      Directory c g book frame (v.erase p big live).ret.data.live ∧
      RoutedTree v p big live c d db ids m w k H mate fb g book frame (desk t) evidence := by
  obtain ⟨fb,rfl⟩ := old.cuts live
  obtain ⟨x,start,same,count,layout,handle⟩ := old.follow_runs one mem coord ptr live
  let initial := old.ranks
  obtain ⟨frame,heap,split_,dis⟩ := Buckets.Lines.partition initial.read initial.cells.kept initial.apart
  obtain ⟨stored,read⟩ := Buckets.Lines.project initial.stored heap initial.off initial.cells.apart
  have origin := (Solo.directory initial read (live_tickets v)).origins _ live
  have dir := Solo.directory initial read (live_tickets (v.erase p big live).ret)
  have keep : Preserves frame (desk x).heap := by
    change Preserves frame x.heap
    rw [same];exact preserves_frame heap split_ dis
  let opened := unpacked (desk x) (ownerAt c v p)
  have before : Lift.Layout c v d db ids opened m w H mate (some fb) := marked_layout layout
  have region : Owner.Layout book w frame opened := Owner.Layout.opened (same.trans heap) split_ dis
  obtain ⟨_,_,state⟩ := layout.ranks
  obtain ⟨y,test_,hold,_,check⟩ := probe_runs v p live big opened before.ranks region
    (initial.old.position state) origin handle seen
  have negative : atZero.target y=some false := check.trans (by simp [bottom])
  have sizeY : y.size=x.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
  have arg : y.reg 33=incidence c p := (hold.same 33 (by decide) (by decide)).trans handle
  obtain ⟨l,k,run,out⟩ := routeTree_runs v p big live y (hold.reuse before)
    (hold.heap.trans (same.trans heap)) split_ dis initial.old origin arg seen bottom cover
  have jump := Routine.branch_runs (P:=Owner.leaf) (Q:=routeTree) negative run
  have enter := Routine.seq_runs 0 test_ jump
  have guarded := eraseEntry_runs v p live (desk x) stored.registry keep handle
    (layout.points _ live).active (congrFun initial.tag p) retireTicket (mainBranch routeTree)
    (t:=l) (by rw [ite_eq_left seen];exact enter)
  let t : Bench := l.extend (x.extra (R:=37) (K:=2))
  have bank := (Owner.remove routeTree).bank_runs (x.extra (R:=37) (K:=2)) guarded
  unfold desk at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 start bank
  have restored : desk t=l := Store.base_extend _ _
  have num : t.reg 37=u.reg 37 := by
    change t.extra (R:=37) (K:=2) 0=_
    change t.reg (Fin.natAdd 37 (0 : Fin 2))=_
    simp only [t,Store.extend,Fin.addCases_right]
    exact count
  have size : x.size≤u.size := start.output_size
  refine ⟨t,k,frame,fb,full.mono (by omega) (peak size sizeY),?_,num,rfl,heap,split_,dir,?_⟩
  · intro miss body dst time cap next
    rw [restored] at next
    let arm := Routine.seq 0 routeTree body
    have call := Routine.seq_runs 0 run next
    have branch := Routine.branch_runs (P:=Owner.leaf) (Q:=arm) negative call
    have action := Routine.seq_runs 0 test_ branch
    have protected_ := eraseEntry_runs v p live (desk x) stored.registry keep handle
      (layout.points _ live).active (congrFun initial.tag p) miss (mainBranch arm)
      (t:=dst) (by rw [ite_eq_left seen];exact action)
    have step := (Owner.removeWith miss arm).bank_runs (x.extra (R:=37) (K:=2)) protected_
    unfold desk at step
    rw [Store.extend_base] at step
    have eq : t.extra (R:=37) (K:=2)=x.extra (R:=37) (K:=2) := by
      funext i
      simp [t,Store.extra,Store.extend]
    rw [eq]
    exact (Routine.seq_runs 0 start step).mono (by omega) (by
      change max u.size (max x.size (max x.size (max y.size (max (y.size+_) cap))))≤_
      omega)
  rw [restored]
  exact out

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
