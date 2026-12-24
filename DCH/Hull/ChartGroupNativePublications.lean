module

public import DCH.Hull.ChartGroupNativePost
import Mathlib.Tactic

/-! Read the promotion stack backwards, emitting the publication commands in ascending rank order. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

variable {cs : List Change} {c : Change} {after_ : Word}

def Stack (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory) (H : Rows 9) :
    Word → List (Birth rep) → Prop
  | w,[] => w=.nil
  | w,b::bs => ∃prev,ItemAt hs d H b prev w ∧ Stack hs d H prev bs

theorem Stack.more (q : Stack hs d H w events) (ext : Extends H J) :
    Stack hs d J w events := by
  induction events generalizing w with
  | nil => exact q
  | cons x xs ih =>
    obtain ⟨prev,hit,tail⟩ := q
    exact ⟨prev,hit.more ext,ih tail⟩

theorem Reports.stack (q : Reports hs d H history events w) {prior : List (Birth rep)}
    (start : Stack hs d H history prior) : Stack hs d H w (events.reverse++prior) := by
  induction q generalizing prior with
  | done => exact start
  | more item _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih ⟨_,item,start⟩

theorem issuing_runs (hs : Merger.Spec op rep φ C) (s : Registers)
    (test : active.target s=some (decide (s.reg 23≠.nil)))
    (st : Stack hs d s.heap (s.reg 23) events) (tail : Commands d s.heap (s.reg 6) cs) :
    let n := (events.map bill).sum
    ∃t,issuing.Runs s t (64*n+1) (s.size+2*n) ∧ Extends s.heap t.heap ∧
      t.reg 4=s.reg 4 ∧ t.reg 22=s.reg 22 ∧ Commands d t.heap (t.reg 6) (events.reverse.map changeOf++cs) := by
  induction events generalizing s cs with
  | nil =>
    have stop : active.target s=some false := by
      rw [test,show s.reg 23=.nil from st];rfl
    exact ⟨s,Routine.while_done stop,Extends.refl _,rfl,rfl,tail⟩
  | cons event events ih =>
    obtain ⟨prev,item,rest⟩ := st
    have go : active.target s=some true := by
      obtain ⟨_,_,_,_,_,_,_,ptr,_⟩ := item.stored
      rw [test,ptr];rfl
    obtain ⟨u,run,ext,held,saved,log,guard_,data⟩ := issueOne_runs s item tail
    rw [←log] at guard_ rest
    obtain ⟨t,loop,growth,kept,back,out⟩ := ih u guard_ (rest.more ext) data
    have full := Routine.while_step (reg:=11) go run loop
    have := run.output_size
    have pos : 0<bill event := Nat.succ_pos _
    simp only [List.map_cons,List.sum_cons,List.reverse_cons,List.map_append,List.map_nil,
      List.append_assoc,List.singleton_append]
    exact ⟨t,full.mono (by omega) (by omega),ext.trans growth,kept.trans held,back.trans saved,out⟩

def beginIssue : Fragment := .seq (ops [.assignment (.clear 6),.assignment (.clear 20)]) (flagAt 23)
def publications : Controller := .seq 11 (beginIssue.code 11) issuing

theorem publications_runs (hs : Merger.Spec op rep φ C) (s : Registers)
    (st : Reports hs d s.heap .nil events (s.reg 23)) :
    let n := (events.map bill).sum
    ∃t,publications.Runs s t (64*n+13) (s.size+2*n) ∧ Extends s.heap t.heap ∧
      t.reg 4=s.reg 4 ∧ t.reg 22=s.reg 22 ∧ Commands d t.heap (t.reg 6) (events.map changeOf) := by
  let u := (s.put 6 .nil).put 20 .nil
  have ev : beginIssue.exec s=some (flagged 23 u) := by
    simp [beginIssue,ops,flagAt,assign,Script.exec,Atom.exec,Assignment.eval,mark_ok,flagged,u]
  have test := (flagAt_runs u 23 rfl).2.2.2
  have stack := st.stack (prior:=[]) rfl
  rw [List.append_nil] at stack
  obtain ⟨t,loop,ext,kept,back,output⟩ :=
    issuing_runs (cs:=[]) hs (flagged 23 u) test stack rfl
  rw [List.map_reverse,List.sum_reverse] at loop
  rw [List.reverse_reverse,List.append_nil] at output
  have full := Routine.seq_runs 11 (beginIssue.sound 11 ev).1 loop
  exact ⟨t,full.mono (by rw [show beginIssue.cost=11 from rfl];omega)
    (max_le (Nat.le_add_right ..) le_rfl),ext,kept,back,output⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
