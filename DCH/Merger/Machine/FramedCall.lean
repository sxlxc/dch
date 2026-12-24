module

public import DCH.Machine.FramedCalls
public import DCH.Merger.Program
import Mathlib.Tactic

/-! The public merger ABI on a shared heap. The real linked output spine
is collected in its hosted address space. Caller records are retained. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Framed
open PointerMachine HeapFrame
open scoped Classical

variable (P : Program) (frame : Rows P.machine.fields)

def result (r : CallResult P.machine.State) : CallResult P.machine.State :=
  ⟨placeState frame r.state,r.output.map (shift frame),r.time,r.peak+frame.keys.card⟩

theorem nodes {h : Heap P} {head : Word} {ns data : List ℕ} (read : Nodes P h head ns data) :
    Nodes P (place frame h) (word (shift frame) head) (ns.map (shift frame)) (data.map (shift frame)) := by
  induction read with
  | nil => exact .nil
  | @cons n a record ns as lk ptr tail ih =>
    exact .cons ((embed_place frame h).localRow _ _ lk) (by simp [ptr,word]) ih

theorem erase (h : Heap P) (i : ℕ) : (place frame h).erase (shift frame i)=place frame (h.erase i) := by
  have away : shift frame i∉frame.keys := by
    intro h;have lt := below h;change boundary frame+i<boundary frame at lt;omega
  exact ((embed_place frame h).erase i away).determined (embed_place frame (h.erase i))

theorem releaseList (ns : List ℕ) (h : Heap P) :
    (ns.map (shift frame)).foldl (fun k a => k.erase a) (place frame h)=place frame (ns.foldl (fun k a => k.erase a) h) := by
  induction ns generalizing h with
  | nil => rfl
  | cons a ns ih =>simp only [List.map_cons,List.foldl_cons,erase P frame,ih]

theorem finishes {s : P.machine.State} {r : CallResult P.machine.State} (finish : P.finishes s r) :
    P.finishes (placeState frame s) (result P frame r) := by
  obtain ⟨ns,list,nd,post⟩ := finish
  refine ⟨ns.map (shift frame),nodes P frame list,nd.map (shift frame).injective,?_⟩
  dsimp only [result,placeState,atHeap]
  rw [post,releaseList P frame]

theorem evaluates {s : P.machine.State} {r : CallResult P.machine.State} (ev : P.evaluates s r) :
    P.evaluates (placeState frame s) (result P frame r) := by
  obtain ⟨t,run,done,clock,peak⟩ := ev
  exact ⟨placeState frame t,call frame run,finishes P frame done,clock,by simp only [result,call_space,peak]⟩

theorem pointAt {s : P.machine.State} {a : ℕ} {p : Point} (input : P.pointAt s a=some p) :
    P.pointAt (placeState frame s) (shift frame a)=some p := by
  cases lk : s.heap.lookup a with
  | none => simp [Program.pointAt,lk] at input
  | some r =>
    have rd := (embed_place frame s.heap).localRow _ _ lk
    cases x : r (P.field 0) <;> cases y : r (P.field 1) <;> simp [Program.pointAt,lk,x,y] at input
    simpa [Program.pointAt,placeState,atHeap,rd,x,y,word,-shift_apply] using input

theorem baseOf {s : P.machine.State} {a b : ℕ} (input : P.baseOf s a=some b) :
    P.baseOf (placeState frame s) (shift frame a)=some (shift frame b) := by
  cases lk : s.heap.lookup a with
  | none => simp [Program.baseOf,lk] at input
  | some r =>
    have rd := (embed_place frame s.heap).localRow _ _ lk
    cases x : r (P.field 0) <;> simp [Program.baseOf,lk,x] at input
    subst b;simp [Program.baseOf,placeState,atHeap,rd,x,word,-shift_apply]

theorem read {s : P.machine.State} {a : ℕ} {p : Point} (input : P.read s a=some p) :
    P.read (placeState frame s) (shift frame a)=some p := by
  obtain ⟨b,addr,coords⟩ := Option.bind_eq_some_iff.mp input
  exact Option.bind_eq_some_iff.mpr ⟨_,baseOf P frame addr,pointAt P frame coords⟩

end DCH.Merger.Framed
