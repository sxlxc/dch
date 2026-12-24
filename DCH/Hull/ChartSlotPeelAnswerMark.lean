module

public import DCH.Hull.ChartSlotPeelAnswer
import Mathlib.Tactic

/-! Mark the freshly allocated packet for preservation before the density branch. -/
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

structure Mark (X : List Cell) (H J : Rows 9) : Prop where
  keys : J.keys=H.keys
  same : ∀i f,i∉X.map Cell.addr ∨ f≠2 →
    FingerTree.Code.read J i f=FingerTree.Code.read H i f
  off : ∀x∈X,Dormant J x.addr

theorem Mark.chain (out : Mark X H J) (ch : Merger.Physical.Chain H 1 Y) :
    Merger.Physical.Chain J 1 Y := by
  apply build_chain _ ((chain_fields ch).copy (fun i _ => out.same i 1 (.inr (by decide))))
  intro c h
  obtain ⟨ptr,cell⟩ := Chain.hasPayload ch h
  exact ⟨(out.same _ _ (.inr (by decide))).trans ptr,
    base_copy cell (fun f hf => out.same _ f (.inr (by omega)))⟩

theorem Mark.trans (one : Mark [x] H J) (rest : Mark X J K) (uniq : x.addr∉X.map Cell.addr) :
    Mark (x::X) H K := by
  refine ⟨rest.keys.trans one.keys,?_,?_⟩
  · intro i f h
    simp only [List.map_cons,List.mem_cons] at h
    exact (rest.same i f (by tauto)).trans (one.same i f
      (by simp only [List.map_cons,List.mem_cons,List.map_nil,List.not_mem_nil];tauto))
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact (rest.same _ _ (.inl uniq)).trans (one.off _ List.mem_cons_self)
  exact rest.off _ h

def init : Script 16 9 := .seq
  (ops [.assignment (.copy 2 0),.assignment (.clear 3),.assignment (.constant 0 5)]) Tape.guard_
def edit : Script 16 9 := ops [.read 0 1 1,.write 0 2 5,.assignment (.copy 1 0)]
def step : Script 16 9 := .seq edit Tape.guard_
def loop : Routine 16 9 := .repeatWhile Tape.test 0 (step.code 0)
def program : Routine 16 9 := .seq 0 (init.code 0) loop
theorem growing : Growing program :=
  (script_effect true _ _).seq ((script_effect true _ _).loop _ _) _

def edited (a : ExtractorMove.Mem) (x : Cell) (X : List Cell) (v : Fin 9 → Word) :
    ExtractorMove.Mem :=
  ⟨Function.update (Function.update a.reg 1 (head X)) 0 (head X),
    a.heap.insert x.addr (Function.update v 2 (.scalar 0))⟩

theorem one (ch : Merger.Physical.Chain a.heap 1 (x::X))
    (pos : a.reg 0=.ptr x.addr) (nil : a.reg 5=.scalar 0) :
    ∃b,edit.exec a=some b ∧ b.size=a.size ∧ Mark [x] a.heap b.heap ∧
      b.reg 0=head X ∧ b.reg 3=a.reg 3 ∧ b.reg 5=a.reg 5 ∧ b.reg 4=a.reg 4 ∧ b.reg 2=a.reg 2 := by
  obtain ⟨v,rd,_,link,_⟩ := ch
  have here : x.addr∈a.heap.keys := Finmap.mem_of_lookup_eq_some rd
  refine ⟨edited a x X v,?_,?_,⟨?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl⟩

  · simp [edit,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,edited,pos,rd,link,nil]
  · simp [edited,Store.size,FingerTree.Code.insertKeys,here]
  · simp [edited,FingerTree.Code.insertKeys,here]
  · intro i f h
    by_cases diff : i=x.addr
    · subst i
      have ne := h.resolve_left (by simp)
      simp [edited,FingerTree.Code.read,rd,ne]
    simp [edited,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ diff]
  intro y hy
  cases List.mem_singleton.mp hy
  simp [Dormant,edited,FingerTree.Code.read]

theorem loop_runs (ch : Merger.Physical.Chain a.heap 1 X)
    (pos : a.reg 0=head X) (nil : a.reg 3=.nil) (zero : a.reg 5=.scalar 0)
    (check : Tape.Check a) :
    ∃b,loop.Runs a b (18*X.length+1) a.size ∧ b.size=a.size ∧
      Mark X a.heap b.heap ∧ b.reg 4=a.reg 4 ∧ b.reg 2=a.reg 2 := by
  induction X generalizing a with
  | nil =>
    have stop : Tape.test.target a=some false := by rw [check,pos,nil];rfl
    exact ⟨a,Routine.while_done (reg:=0) (body:=step.code 0) stop,rfl,
      ⟨rfl,fun _ _ _ => rfl,by simp⟩,rfl,rfl⟩
  | cons x X ih =>
    have go : Tape.test.target a=some true := by rw [check,pos,nil];rfl
    obtain ⟨b,ev,size,change,hd,nil_,zero_,top,head_⟩ := one ch pos zero
    obtain ⟨eg,next⟩ := Tape.guard_exec b
    have ready : step.exec a=some (Tape.guarded b) := by
      rw [step,Script.exec,ev];exact eg

    obtain ⟨c,rest,amount,post,here,back⟩ := ih (a:=Tape.guarded b)
      (change.chain ch.tail) hd (nil_.trans nil) (zero_.trans zero) next
    have seq_ := Routine.while_step (reg:=0) go (step.sound 0 ready).1 rest
    have cost_ : step.cost≤16 := by decide
    have sz : (Tape.guarded b).size=a.size := size
    exact ⟨c,seq_.mono (by rw [List.length_cons];omega) (by omega),amount.trans sz,
      change.trans post (List.nodup_cons.mp ch.nodup).1,here.trans top,back.trans head_⟩

theorem runs (ch : Merger.Physical.Chain a.heap 1 X) (pos : a.reg 2=head X) :
    ∃b,program.Runs a b (18*X.length+20) a.size ∧ b.size=a.size ∧
      Mark X a.heap b.heap ∧ b.reg 4=a.reg 4 ∧ b.reg 2=a.reg 2 := by
  let z := ((a.put 0 (a.reg 2)).put 3 .nil).put 5 (.scalar 0)
  obtain ⟨go,check⟩ := Tape.guard_exec z
  have ev : init.exec a=some (Tape.guarded z) := go
  obtain ⟨b,run,size,change,top,hd⟩ :=
    loop_runs (a:=Tape.guarded z) ch pos rfl rfl check
  have eq : (Tape.guarded z).size=a.size := rfl
  have ci : init.cost≤18 := by decide
  exact ⟨b,(Routine.seq_runs 0 (init.sound 0 ev).1 run).mono (by omega) (by omega),
    size,change,top,hd⟩

end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
