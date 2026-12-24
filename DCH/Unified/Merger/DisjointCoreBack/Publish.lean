module
public import DCH.Unified.Merger.DisjointCoreBack.Emit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open TieBookWrapper (Returned)

namespace Hull

structure Window where
  root : ℕ
  pre : ℕ
  post : ℕ
  head : Word

def Window.edges (z : Window) (v : TieBookWrapper.Data) (ps : List Point) :=
  chain z.pre z.post (ids v ps)

def Window.heap (z : Window) (v : TieBookWrapper.Data) (ps : List Point) (h : Heap) :=
  updField (sew h (z.edges v ps)) (some z.root) 8 z.head

def Window.regs (z : Window) : Fin 16 → Word :=
  ![.nil,.ptr z.pre,.ptr z.post,z.head,.nil,.nil,.nil,.nil,.nil,.ptr z.root,.nil,.nil,.nil,.nil,.nil,.nil]

def Window.walk (z : Window) (zs : List Job) : Fin 16 → Word :=
  ![.ptr z.pre,boxHead zs,.ptr z.post,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

structure Ready (z : Window) (v : TieBookWrapper.Data) (ps : List Point) (h : Heap) : Prop where
  line : Line h z.pre z.post (ids v ps)
  root : z.root ∈ h.keys
  off : z.root ∉ ids v ps ++ [z.post]
  payload : Payload v h ps

variable {z : Window} {v : TieBookWrapper.Data} {ps : List Point} {h f : Heap}

theorem Ready.links (a : Ready z v ps h) {e : Edge} (m : e ∈ z.edges v ps) :
    Field (z.heap v ps h) e.1 9 (.ptr e.2) ∧ Field (z.heap v ps h) e.2 8 (.ptr e.1) := by
  obtain ⟨l,r⟩ := a.line.links m
  have ne : e.2 ≠ z.root := by
    intro eq
    apply a.off
    rw [← eq,← (ends z.pre z.post (ids v ps)).2]
    exact List.mem_map_of_mem m
  exact ⟨l.keep (.inr (by decide)),r.keep (.inl ne)⟩

theorem Ready.values (a : Ready z v ps h) : Payload v (z.heap v ps h) ps := by
  intro q m
  obtain ⟨l,r⟩ := a.payload q m
  constructor
  · exact (l.sew (es:=z.edges v ps) (fun _ _ => ⟨.inr (by decide),.inr (by decide)⟩)).keep
      (.inr (by decide))
  exact (r.sew (es:=z.edges v ps) (fun _ _ => ⟨.inr (by decide),.inr (by decide)⟩)).keep
    (.inr (by decide))

def finish (flip : Bool) : TieBookWrapper.Code :=
  .seq 8 (rWrite 9 8 3) (if flip then rRead 1 9 0 else emit)

def Output (flip : Bool) (v : TieBookWrapper.Data) (ps : List Point) (t : Mem) (core f : Heap) :=
  if flip then Split t.heap core f ∧ t.reg 0 = front (ids v ps)
  else Returned v t.heap core f (t.reg 0) ps

theorem finish_runs (flip : Bool) (a : Ready z v ps h) {g : Heap}
    (sp : Split g (sew h (z.edges v ps)) f) (one : flip = true → ps.length = 1) :
    ∃ t, (finish flip).Runs ⟨z.regs,g⟩ t (30*ps.length+14) (g.keys.card+ps.length) ∧
      t.reg 9 = .ptr z.root ∧ Output flip v ps t (z.heap v ps h) f := by
  have m : z.root ∈ sew h (z.edges v ps) := by rw [← Finmap.mem_keys,domain];exact a.root
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp m
  have go := rWrite_runs (⟨z.regs,g⟩ : Mem) 9 8 3 (show z.regs 9 = .ptr z.root from rfl) (sp.read rd)
  let u : Mem := ⟨z.regs,updField g (some z.root) 8 z.head⟩
  have run : (rWrite 9 8 3).Runs ⟨z.regs,g⟩ u 1 g.keys.card := by
    unfold u;rw [updField,sp.read rd];exact go
  have part : Split u.heap (z.heap v ps h) f :=
    sp.poke (n:=some z.root) (by rintro _ ⟨⟩;exact m) 8 z.head
  have path : Forward v (z.heap v ps h) z.pre z.post ps := fun _ k => (a.links k).1
  have sz := run.output_size
  cases flip
  · have off : z.post ∉ ids v ps := by
      have nd := (List.nodup_cons.mp a.line.nd).2
      exact fun n => (List.nodup_append.mp nd).2.2 _ n _ List.mem_cons_self rfl
    obtain ⟨t,call,root,out⟩ := emit_runs part a.values path off rfl rfl rfl
    exact ⟨_,(Routine.seq_runs 8 run call).mono (by omega) (by omega),root,out⟩
  obtain ⟨q,eq⟩ := List.length_eq_one_iff.mp (one rfl)
  obtain ⟨row,lk,next_⟩ := path.peek
  have last := rRead_runs u 1 9 0 (show u.reg 1 = .ptr z.pre from rfl) (part.read lk)
  refine ⟨_,(Routine.seq_runs 8 run last).mono (by omega) (by omega),rfl,part,?_⟩
  change row 9 = _
  rw [next_,eq];rfl

end Hull

end DCH.Unified.Merger.DisjointCoreBack
