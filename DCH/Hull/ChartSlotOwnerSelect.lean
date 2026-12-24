module

public import DCH.Hull.ChartSlotOwnerProbe
import Mathlib.Tactic

/-! Exact register path from a visible ticket through its origin to the physical owning slot and the bounded leaf test. -/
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

theorem bottom_read (v : Tagged hs hp j) (big : 256≤j)
    {u : Host 24} (ok : Occupied v d db ids u m w frame H mate)
    {r : Route (epochHeight j)} (hit : r∈v.data.frame.epoch.head.ranks.flatten) :
    let b := v.data.frame.epoch.head.ranks.headD []
    ∃i row,u.reg 10=.ptr i ∧ w.lookup i=some row ∧ row 0=Slot.first db.addr b ∧
      Slot.Chain db.addr m b ∧ b.length≤j ∧ (db.addr r∈b.map db.addr ↔ r∈b) := by
  let e := v.data.frame.epoch
  let b := e.head.ranks.headD []
  have mem : b∈e.head.ranks := by
    change r∈e.head.ranks.flatten at hit
    unfold b;cases h : e.head.ranks
    · rw [h] at hit;cases hit
    · exact List.mem_cons_self
  have norm : DCH.Blocks.normalized (degree j) (e.head.ranks.map List.length) := by
    rw [show e.head.ranks.map List.length=DCH.Blocks.schedule (degree j) e.count from e.valid.2.1.1]
    exact (DCH.Blocks.schedule_spec
      (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1) _).1
  have size := (norm _ (List.mem_map_of_mem mem)).le.trans (epoch_scales big).2.2.2.2
  have names := ok.state.ready.rank.names
  have address : db.addr r∈b.map db.addr ↔ r∈b := by
    constructor
    · intro yes
      obtain ⟨a,ha,id⟩ := List.mem_map.mp yes
      have eq : a=r := ok.state.ready.pool.table.inj
        (names _ (List.mem_flatten.mpr ⟨_,mem,ha⟩)) (names _ hit) id
      exact eq ▸ ha
    · exact List.mem_map_of_mem
  have first_ : ∃i row,u.reg 10=.ptr i ∧ m.lookup i=some row ∧ row 0=Slot.first db.addr b := by
    have root : u.reg 10=front ids .nil := ok.state.ready.root
    have headers := ok.state.ready.rank.header
    change Blocks.Table db.addr m ids e.head.ranks at headers
    unfold b
    generalize e.head.ranks=bs at headers mem ⊢
    cases headers with
    | empty => cases mem
    | cons hd _ =>
      obtain ⟨row,rd,a,_⟩ := hd
      exact ⟨_,_,root,rd,a⟩
  obtain ⟨i,row,ptr,rd,init_⟩ := first_
  obtain ⟨z,hz,link⟩ := raw_first ok.rank ok.start.data.heap rd
  exact ⟨i,z,ptr,hz,link.trans init_,ok.state.ready.rank.rows b mem,size,address⟩

structure Chosen (s t : Desk) : Prop where
  heap : t.heap=s.heap
  same : ∀i : Fin 37, 4 ≤ i.val → i≠8 → t.reg i=s.reg i

theorem Chosen.handles_eq {t : Desk} (q : Chosen s t) :
    handles (ports t)=handles (ports s) := by
  funext i;fin_cases i
  · exact q.same 5 (by decide) (by decide)
  · exact q.same 10 (by decide) (by decide)
  · exact q.same 12 (by decide) (by decide)
  · exact q.same 13 (by decide) (by decide)
  · exact q.same 14 (by decide) (by decide)
  · exact q.same 25 (by decide) (by decide)

theorem probe_runs (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) (big : 256≤j)
    (s : Desk) (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (layout : Layout book w frame s) (old : Position v db g book)
    (origin : Origin c g frame p) (arg : s.reg 33=incidence c p) (seen : Visible v p live) :
    ∃t,probe.Runs s t (8*j+14) s.size ∧ Chosen s t ∧
      t.reg 8=.ptr (db.addr (Slot.target v p live)) ∧
      atZero.target t=some (decide (rankZero v p live)) := by
  obtain ⟨a,saved,occupied⟩ := wait
  obtain ⟨i,row,root,rd,first_,line,lim,iff_⟩ :=
    bottom_read v big occupied (Slot.target_active v p live)
  rw [show a.reg 10=s.reg 10 from congrFun saved 1] at root
  obtain ⟨node,here,ptr⟩ := origin
  obtain ⟨z,found,slot⟩ := old.at_target live seen
  let u := ((s.put 8 (z 0)).put 1 (row 0)).put 3 .nil
  have ev : (ops [.read 33 3 8,.read 8 0 8,.read 10 0 1,.assignment (.clear 3)]).exec s=some u := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,incidence,arg,layout.resident here,ptr,
      layout.lookup found,root,layout.saved rd,u]
  have start : startSeek.exec s=some (searching u) := by
    rw [startSeek,Script.exec,ev];exact (stopping_exec u rfl).1
  obtain ⟨t,loop,heap,held,check⟩ :=
    bottomLoop_runs (searching u) (stopping_exec u rfl).2 layout.assemble.1
      occupied.rank occupied.start.data.heap slot line first_
  have both := Routine.seq_runs 0 (startSeek.sound 0 start).1 loop
  have price_ : Script.cost startSeek=12 := rfl
  refine ⟨t,both.mono (by omega) (max_le le_rfl le_rfl),⟨heap,?_⟩,
    (held 8 (by decide)).trans slot,?_⟩
  · intro i hi ne8
    have ne (j : Fin 37) (lt : j.val<4) : i≠j := fun eq => Nat.not_lt_of_ge hi (eq.symm ▸ lt)
    rw [held _ hi]
    simp [u,searching,Store.put,Function.update_of_ne (ne 1 (by decide)),
      Function.update_of_ne (ne 2 (by decide)),Function.update_of_ne (ne 3 (by decide)),
      Function.update_of_ne ne8]
  · rw [check];congr 1;exact decide_eq_decide.mpr iff_

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
