module

public import DCH.Hull.ChartSlotArchiveLogStep
import Mathlib.Tactic

/-! Live steps use the unchanged cursor update. Dead steps also prepend a private record. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {bs : List Bill}

variable {ps : List Point}

theorem Scanning.ledger_advance (w : Word)
    (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate) (alive : x.point∈L) :
    ∃t,recordedBody.Runs (ledger s w) (ledger t w) 30 s.size ∧ Safe s t ∧
      Scanning hs ranks d node frame L A (P++[x]) X B l t H m mate := by
  obtain ⟨u,read_,same,here,ready⟩ := mark_runs st.ok
    (A:=A++P) (B:=X++B) st.family.current st.pos (st.flags _ st.contains)
  rw [decide_eq_true alive] at here
  obtain ⟨v,hit,_,link⟩ := st.nextCell
  have at_ : u.reg 0=.ptr x.addr := (same.2 _ (.inl rfl)).trans st.pos
  have ev : (ops [.read 0 1 0]).exec u=some (u.put 0 (head (X++B))) := by
    simp [ops,Script.exec,Atom.exec,at_,same.1,hit,link]
  obtain ⟨eg,guarded_⟩ := guarded_exec (u.put 0 (head (X++B)))
  have nxt : advance.exec u=some (guarded (u.put 0 (head (X++B)))) := by
    rw [advance,Script.exec,ev];exact eg
  have yes : choose.target (ledger u w)=some true := here
  have run := Routine.seq_runs 0 ((mark.code 0).bank_runs (fun _ : Fin 1 => w) read_)
    (Routine.branch_runs (Q:=.seq 0 note (body.bank 1)) (P:=(advance.code 0).bank 1)
      yes ((advance.code 0).bank_runs _ (advance.sound 0 nxt).1))
  have size : u.size=s.size := congrArg (fun h => h.keys.card) same.1
  refine ⟨_,run.mono (by decide) (by change max s.size (max u.size u.size)≤s.size;rw [size];simp),?_,?_,st.joined,
    ⟨ready.heap,ready.dis,ready.packed_,ready.release⟩,st.closed,st.flags,?_,
    guarded_,rfl,?_,(same.2 _ (.inr (by decide))).trans st.last,
    (same.2 _ (.inr (by decide))).trans st.root,(same.2 _ (.inr (by decide))).trans st.zero⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact same.2 _ (.inr (by decide))
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using st.family
  · intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact st.seen _ hy
    cases List.mem_singleton.mp hy
    exact alive
  · rw [List.append_assoc,List.singleton_append]
    exact (same.2 35 (.inr (by decide))).trans st.first

set_option maxRecDepth 4096 in
theorem Scanning.ledger_drop (old : ProtectedLog H m mate w ps)
    (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate) (dead : x.point∉L) :
    ∃t J k next Y a,∃r : Block rep,∃b : Bill,
      recordedBody.Runs (ledger s w) (ledger t a) (b.time+80) (s.size+b.space+1) ∧
      ProtectedLog J k next a (x.point::ps) ∧
      Safe s t ∧ Kept H m mate J k next ∧
      Issued hs ranks d node H J b ∧ b.point=x.point ∧ b.source=l.lines ∧ 2^b.sets.length=l.weight ∧
      Y.map Cell.point=packet l.lines x.point ∧
      r.lines=l.lines.erase x.point ∧ r.weight=l.weight ∧ Present r ∧
      Scanning hs ranks d node frame L A P (Y++X) B r t J k next := by
  obtain ⟨u,stage,same,here,ok⟩ := mark_runs st.ok
    (A:=A++P) (B:=X++B) st.family.current st.pos (st.flags _ st.contains)
  rw [decide_eq_false dead] at here
  obtain ⟨at_,safe⟩ := st.after_mark same ok
  obtain ⟨v,b,a,push,pass,keep,new_,at_'⟩ := at_.note_runs old
  obtain ⟨t,J,k,next,Y,r,del,step,hold,more,rest⟩ := at_'.drop_runs dead
  have no : choose.target (ledger u w)=some false := here
  have run := Routine.seq_runs 0 ((mark.code 0).bank_runs (fun _ : Fin 1 => w) stage)
    (Routine.branch_runs (P:=(advance.code 0).bank 1) (Q:=.seq 0 note (body.bank 1)) no
      (Routine.seq_runs 0 push (body.bank_runs (fun _ : Fin 1 => a) step)))
  refine ⟨t,J,k,next,Y,a,r,del,run.mono ?_ ?_,new_.kept more,safe.trans (pass.trans hold),
    keep.trans more,rest⟩
  · omega
  have size : u.size=s.size := congrArg (fun h => h.keys.card) same.1
  have sc : v.size≤u.size+1 := push.output_size
  change max s.size (max u.size (max (u.size+1) (v.size+del.space)))≤_
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
