module

public import DCH.Hull.ChartSlotGroveDeferredSplice
import Mathlib.Tactic

/-! Inspect one shell, advance the cursor on live output and set up the actual nested PM call on deleted output. -/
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

structure Scanning (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node : ℕ) (frame : Rows 6) (L : Finset Point)
    (A P X B : List Cell) (l : Block rep) (s : Machine) (H : Rows 9) (m : Rows 6)
    (mate : ℕ → ℕ) : Prop where
  family : Family hs ranks ∅ d H l node ((A++P)++(X++B))
  joined : 1<l.weight
  ok : Descent.Ready s H mate m frame
  closed : Lift.Closed H
  flags : Flags d H mate m frame L l.lines
  seen : ∀x∈P,x.point∈L
  guarded_ : Guard s
  pos : s.reg 0=head (X++B)
  first : s.reg 35=head (P++(X++B))
  last : s.reg 34=head B
  root : s.reg 4=.ptr node
  zero : s.reg 8=.nil

def Safe (s t : Machine) := ∀i : Fin 37,i∈[5,10,12,13,14] → t.reg i=s.reg i

theorem Safe.trans (a : Safe s t) (b : Safe t u) : Safe s u :=
  fun i h => (b i h).trans (a i h)

theorem Scanning.nextCell (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate) :
    ∃r,s.heap.lookup x.addr=some r ∧ r 0=.ptr (d.base x.point) ∧ r 1=head (X++B) := by
  have top := st.family.current
  have split {Y : List Cell}
      (a : Merger.Physical.Chain H 1 (Y++x::(X++B))) : Merger.Physical.Chain H 1 (x::(X++B)) := by
    induction Y with
    | nil => exact a
    | cons _ _ ih => exact ih a.tail
  obtain ⟨v,found,eq,nxt,_⟩ := split (Y:=A++P) top.thread.cells
  obtain ⟨r,hit,lo⟩ := (st.ok.packed_.at_ _ _ found).low
  exact ⟨r,st.ok.lookup hit,(lo 0).trans
    (eq.trans (congrArg Word.ptr (top.hull.handles x (by simp)))),(lo 1).trans nxt⟩

theorem Scanning.contains (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate) :
    x.point∈l.lines := by
  apply upperVertices_subset _ (mem_upperChain.mp _)
  rw [←st.family.current.hull.points]
  exact List.mem_map_of_mem (by simp)

theorem Scanning.liveGuard (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate) :
    test.target s=some true := by
  have nd := st.family.current.thread.cells.nodup
  rw [List.map_append] at nd
  rw [st.guarded_,st.pos,st.last,decide_eq_true (start_ne (List.nodup_append.mp nd).2.1 (by simp))]

theorem Scanning.doneGuard (st : Scanning hs ranks d node frame L A P [] B l s H m mate) :
    test.target s=some false := by rw [st.guarded_,st.pos,st.last,List.nil_append];simp

theorem Scanning.advance_runs
    (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate) (alive : x.point∈L) :
    ∃t,body.Runs s t 30 s.size ∧ Safe s t ∧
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
  have run := Routine.seq_runs 0 read_
    (Routine.branch_runs (Q:=prune) (P:=advance.code 0) here (advance.sound 0 nxt).1)
  have size : u.size=s.size := congrArg (fun h => h.keys.card) same.1
  refine ⟨_,run.mono (by decide) (by rw [size];simp),?_,?_,st.joined,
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

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
