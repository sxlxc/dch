module

public import DCH.Parametric.BucketWalk
import Mathlib.Tactic

/-! Detach every actual membership in a saved bucket. The loop traverses
the saved rows while it changes the original circular incidence lists. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode Parametric Incidence
open Registry.Native (Directory Entry front names Cells)
open scoped Classical

def detach : Routine 39 6 := .seq 13 ((assign (.clear 1) : Code).code 13) ((Registry.Native.edit .actual).bank 25)

structure LinksChange (c : Directory) (e : Registry.Native.Extra) (h k : Rows 6) (l : Registry.State) : Prop where
  registry : Registry.Native.At c e k l
  closed : Registry.Native.Closed c l
  keys : k.keys=h.keys
  same : ∀j,j∉c.areaAll → k.lookup j=h.lookup j

theorem detach_runs {c e l i} (s : Mem) (old : Registry.Native.At c e s.heap l) (closed : Registry.Native.Closed c l)
    (live : Ref.line i∈c.nodes.live) (ptr : s.reg 0=.ptr (c.nodes.address (.line i))) :
    ∃t,detach.Runs s t 137 s.size ∧ LinksChange c e s.heap t.heap (Registry.edit .actual l i none).ret := by
  let a := s.put 1 .nil
  have call := Registry.Native.edit_runs (s:=a.base (K:=25)) .actual old live none (by simp [Registry.Native.Room]) ptr rfl
  obtain ⟨v,run,rep,keys,ext_,_⟩ := call
  have lift := (Registry.Native.edit .actual).bank_runs (a.extra (K:=25)) run
  rw [Store.extend_base] at lift
  have start := ((assign (.clear 1) : Code).sound 13 (s:=s) (t:=a) rfl).1
  exact ⟨_,(Routine.seq_runs 13 start lift).mono (by decide) (max_self _).le,⟨rep,closed.edit old .actual live none (by simp [Registry.Native.Room]),keys,ext_⟩⟩

theorem detachLoop_runs (s : Walk.Mem) {c e l} (entries : List Entry) (ids : List ℕ)
    (old : Registry.Native.At c e s.heap l) (closed : Registry.Native.Closed c l)
    (ready : Walk.ready s entries) (cells : Cells c s.heap entries) (order : entries.map Entry.site=ids.map Ref.line)
    (live : ∀i∈ids,Ref.line i∈c.nodes.live) (away : Disjoint (names entries) c.areaAll) :
    ∃t,(Walk.loop detach).Runs s t (147*ids.length+1) s.size ∧ LinksChange c e s.heap t.heap (removeLinks l ids).ret := by
  induction entries generalizing s l ids with
  | nil =>
    cases ids with
    | nil => exact ⟨s,Routine.while_done (Walk.test_nil ready),old,closed,rfl,fun _ _ => rfl⟩
    | cons => simp at order
  | cons x xs ih =>
    cases ids with
    | nil => simp at order
    | cons i is_ =>
      have eq := List.cons.inj order
      let a := (Walk.opened s c x xs).base (K:=4)
      obtain ⟨v,first,z⟩ := detach_runs a old closed (live _ List.mem_cons_self) (by simp [a,Store.base,Walk.opened,Store.put,eq.1])
      obtain ⟨b,body,hb,rest⟩ := Walk.step_runs ready cells first
      have change_ : LinksChange c e s.heap b.heap (Registry.edit .actual l i none).ret := hb ▸ z
      have subset : names xs⊆names (x::xs) := by simp [names]
      have free := away.mono_left subset
      have tail := cells.2.mono (fun j hj => change_.same j (Finset.disjoint_left.mp free hj))
      obtain ⟨t,rec,done_⟩ := ih b is_ change_.registry change_.closed rest tail eq.2 (fun j hj => live _ (.tail _ hj)) free
      have size : b.size=s.size := congrArg Finset.card change_.keys
      have full := Routine.while_step (Walk.test_cons ready) body rec
      refine ⟨t,full.mono (by simp;omega) (by change max (max s.size s.size) (max b.size b.size)≤_;omega),done_.registry,done_.closed,
        done_.keys.trans change_.keys,fun j hj => (done_.same _ hj).trans (change_.same _ hj)⟩

theorem detachAll_runs (s : Walk.Mem) {c e l} (entries : List Entry) (ids : List ℕ)
    (old : Registry.Native.At c e s.heap l) (closed : Registry.Native.Closed c l)
    (ptr : s.reg 39=front entries) (cells : Cells c s.heap entries) (order : entries.map Entry.site=ids.map Ref.line)
    (live : ∀i∈ids,Ref.line i∈c.nodes.live) (away : Disjoint (names entries) c.areaAll) :
    ∃t,(Walk.program detach).Runs s t (147*ids.length+6) s.size ∧ LinksChange c e s.heap t.heap (removeLinks l ids).ret := by
  obtain ⟨a,start,heap,ready⟩ := Walk.intro_runs s ptr
  obtain ⟨t,run,out⟩ := detachLoop_runs a entries ids (heap ▸ old) closed ready (heap ▸ cells) order live away
  have size : a.size=s.size := congrArg (fun h => h.keys.card) heap
  exact ⟨t,(Routine.seq_runs 42 start run).mono (by omega) (by rw [size,max_self]),heap ▸ out⟩

end DCH.IntervalTree.BucketMemory.Native
