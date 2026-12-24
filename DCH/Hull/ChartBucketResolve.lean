module

public import DCH.Hull.ChartBucketPacket
import Mathlib.Tactic

/-! The physical report contains symbolic interval handles and the
stable line descriptors. The shared primary owner is obtained from a
native two-ended search, before packet allocation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Packet
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Report retired
open Sentinels.Symbolic (Report Leaf blockEdits retired)
open Merger.Physical.BridgeCode (Script Atom ops)
open Payload (Source group)
open scoped Classical

def ArcStack (c : Config) (q : Rows 6) (fb : Row) (ticket : Point→ℕ) :
    Word → List Sentinels.Symbolic.Arc → Prop
  | w,[] => w=.nil
  | w,a::xs => ∃i row,w=.ptr i ∧ q.lookup i=some row ∧ c.line (ticket a.point) ∧
    row 1=.ptr (c.registry.nodes.address (.line (ticket a.point))) ∧
    PairAt q fb c.tag (row 2) (row 3) (Key.named c.tag a.lo) (Key.named c.tag a.hi) ∧
    ArcStack c q fb ticket (row 0) xs

def LineStack (c : Config) (q : Rows 6) : Word → List ℕ → Prop
  | w,[] => w=.nil
  | w,j::xs => ∃i row,w=.ptr i ∧ q.lookup i=some row ∧ c.line j ∧
    row 1=.ptr (c.registry.nodes.address (.line j)) ∧ LineStack c q (row 0) xs

variable {c : Config} {q : Rows 6} {fb : Row} {m : Fleet} {epoch : Epoch} {ticket : Point→ℕ}

theorem arc_source {r : Report} {w lo hi u}
    (keys : PairAt q fb c.tag lo hi (Key.named c.tag r.lo) (Key.named c.tag r.hi))
    (stack : ArcStack c q fb ticket w r.arcs.reverse) (active : c.active u) :
    Source c q fb (group (.ptr (c.registry.nodes.address (.head u))) lo hi)
      w (blockEdits ticket r u).reverse := by
  rw [blockEdits,←List.map_reverse]
  generalize r.arcs.reverse=xs at *
  induction xs generalizing w with
  | nil => exact stack
  | cons a xs ih =>
    obtain ⟨i,row,rfl,rd,line,ptr,bounds,rest⟩ := stack
    exact ⟨i,row,rfl,rd,line,ptr,⟨active,rfl,bounds,keys⟩,ih rest⟩

theorem line_source {xs : List ℕ} {w} (stack : LineStack c q w xs.reverse) :
    Source c q fb (group .nil .nil .nil) w (retired xs).reverse := by
  rw [retired,←List.map_reverse]
  generalize xs.reverse=ys at *
  induction ys generalizing w with
  | nil => exact stack
  | cons j ys ih =>
    obtain ⟨i,row,rfl,rd,line,ptr,rest⟩ := stack
    exact ⟨i,row,rfl,rd,line,ptr,⟨rfl,rfl,rfl⟩,ih rest⟩

def arg (i : Fin 12) : Fin (R+4) := Fin.natAdd Write.R i
@[simp] theorem pin_ne_arg (i j) : pin i≠arg j := by
  intro eq
  have h := congrArg Fin.val eq
  change (NavigationRoute.port i).val=Write.R+j.val at h
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (NavigationRoute.port i).isLt (Nat.le_add_right _ _)) h
@[simp] theorem arg_ne_pin (i j) : arg i≠pin j := Ne.symm (pin_ne_arg j i)
@[simp] theorem pin_eq {i j} : pin i=pin j ↔ i=j := by simp [pin,NavigationRoute.port]
@[simp] theorem arg_eq {i j} : arg i=arg j ↔ i=j := by simp [arg]

def setup : Code := ops [.assignment (.copy (arg 1) (pin 1)),.assignment (.copy (arg 2) (pin 2))]
def recover : Code := ops [.assignment (.copy (arg 1) (pin 1)),.assignment (.copy (arg 2) (pin 2)),
  .assignment (.copy (arg 0) (pin 3)),.assignment (.clear (pin 4))]
def resolve : Prog := .seq (pin 4) (setup.code (pin 4))
  (.seq (pin 4) (Locate.search.bank 12) (recover.code (pin 4)))

structure Input (c : Config) (q : Rows 6) (fb : Row) (epoch : Epoch) (ticket : Point→ℕ)
    (s : Mem) (r : Report) : Prop where
  hierarchy : Locate.Index c s.heap epoch fb (s.reg (pin 3))
  root : s.reg (pin 0)=c.root
  keys : PairAt q fb c.tag (s.reg (arg 1)) (s.reg (arg 2)) (Key.named c.tag r.lo) (Key.named c.tag r.hi)
  stack : ArcStack c q fb ticket (s.reg (arg 0)) r.arcs.reverse

structure Resolved (c : Config) (q : Rows 6) (fb : Row) (ticket : Point→ℕ)
    (s : Mem) (r : Report) (d : Option ℕ) : Prop where
  page : s.reg (pin 0)=Registry.Native.page c.registry d
  nil_ : s.reg (pin 4)=.nil
  lines : ∀u,d=some u →
    Source c q fb (group (s.reg (pin 0)) (s.reg (pin 1)) (s.reg (pin 2)))
      (s.reg (pin 3)) (blockEdits ticket r u).reverse

theorem resolve_runs {N : ℕ} (limit : NavigationCompare.clock≤N)
    (s : Mem) (old : Archive c s.heap m epoch q fb) (r : Report)
    (input : Input c q fb epoch ticket s r) :
    ∃t,resolve.Runs s t (Locate.clock N c epoch r.lo r.hi+14) s.size ∧
      t.heap=s.heap ∧ t.reg (pin 1)=s.reg (arg 1) ∧ t.reg (pin 2)=s.reg (arg 2) ∧
        Resolved c q fb ticket t r (Locate.destination c epoch r.lo r.hi) := by
  let a := (s.put (pin 1) (s.reg (arg 1))).put (pin 2) (s.reg (arg 2))
  have init_ : setup.exec s=some a := by
    simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,a]
  let v := a.base (K:=12)
  have main (j) : v.reg (NavigationRoute.port j)=a.reg (pin j) := rfl
  have nav : Locate.Index c v.heap epoch fb (v.reg (NavigationRoute.port 3)) := by
    rw [main,show a.reg (pin 3)=s.reg (pin 3) by simp [a,Store.put]]
    exact input.hierarchy
  have root : v.reg (NavigationRoute.port 0)=c.root := by simp [main,a,Store.put,input.root]
  have pair : PairAt q fb c.tag (v.reg (NavigationRoute.port 1)) (v.reg (NavigationRoute.port 2))
      (Key.named c.tag r.lo) (Key.named c.tag r.hi) := by
    simp [main,a,Store.put];exact input.keys
  obtain ⟨z,go,heap,ptr,room⟩ := Locate.search_runs limit v old nav root r.lo r.hi pair
  let u : Mem := z.extend (a.extra (K:=12))
  have call := Locate.search.bank_runs (a.extra (K:=12)) go
  rw [show v=a.base (K:=12) from rfl,Store.extend_base] at call
  have keep (j) : u.reg (arg j)=s.reg (arg j) := by
    have eq : u.reg (arg j)=a.reg (arg j) := by simp [u,Store.extend,Store.extra,arg]
    rw [eq];simp [a,Store.put]
  have dest : u.reg (pin 0)=Registry.Native.page c.registry (Locate.destination c epoch r.lo r.hi) := by
    rw [show u.reg (pin 0)=z.reg (NavigationRoute.port 0) by simp [u,pin,Store.extend]]
    exact ptr
  let t := (((u.put (pin 1) (s.reg (arg 1))).put (pin 2) (s.reg (arg 2))).put
    (pin 3) (s.reg (arg 0))).put (pin 4) .nil
  have ev : recover.exec u=some t := by
    simp [recover,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,keep]
  have run := Routine.seq_runs (pin 4) (setup.sound (pin 4) init_).1
    (Routine.seq_runs (pin 4) call (recover.sound (pin 4) ev).1)
  have size : u.size≤s.size := go.output_size
  refine ⟨t,run.mono ?_ ?_,heap,by simp [t,Store.put],by simp [t,Store.put],by simp [t,Store.put,dest],by simp [t,Store.put],?_⟩
  · change 4+1+(Locate.clock N c epoch r.lo r.hi+1+8)≤_;omega
  · exact max_le le_rfl (max_le le_rfl size)
  · intro j hj
    simp [t,Store.put,dest,hj,Registry.Native.page,Incidence.Native.ownerWord]
    exact arc_source input.keys input.stack (room j hj)

end DCH.Primal.Physical.ChartIndex.Buckets.Packet
