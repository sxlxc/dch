module

public import DCH.Unified.Merger.MergerBands.Project
import all DCH.Unified.Merger.MergerBands.Vertices
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Tape
open SymbolicCreate
open Vertices (Acc Entry push row front)

/-- A half-open interval on field 4. The fence may be a live row.
No temporary cut or write to a persistent row is required. -/
def Path (h : Rows 10) (stop : Word) : Word → List Patch.Entry → Prop
  | w, [] => w = stop
  | w, c :: cs => w = .ptr c.1 ∧ Word.ptr c.1 ≠ stop ∧
    ∃ r, h.lookup c.1 = some r ∧ Path h stop (r 4) cs

theorem Path.mono {h f : Rows 10} {stop w : Word} {cs : List Patch.Entry}
    (a : Path h stop w cs) (inc : HeapSub h f) : Path f stop w cs := by
  induction cs generalizing w with
  | nil => exact a
  | cons c cs ih =>
    obtain ⟨ptr,ne,r,lk,tail⟩ := a
    exact ⟨ptr,ne,r,inc _ _ lk,ih tail⟩

def loop : CertRefine.Program := repeatWhileNeq 0 10 8 (push.toRoutine 8)
def project : CertRefine.Program := .seq 8 Copy.init (.seq 8 loop (reverseSpine 2 1 0 2 8))

variable {s : Mem} {h f : Rows 10} {es : List Entry} {cs : List Patch.Entry}

theorem loop_runs (src : Path f (s.reg 10) (s.reg 0) cs) (acc : Acc s h f es) (nil : s.reg 8 = .nil) :
    ∃ t g ys, loop.Runs s t (17*cs.length+1) (s.size+cs.length) ∧ Acc t g f ys ∧
      ys.map Prod.snd = cs.reverse ++ es.map Prod.snd := by
  induction cs generalizing s h es with
  | nil => exact ⟨s,h,es,whileNeq_done src,acc,rfl⟩
  | cons c cs ih =>
    obtain ⟨cur,diff,r,l,tail⟩ := src
    let a := s.heap.keys.sup Nat.succ
    let v := row c.1 (s.reg 1)
    let u : Mem := ⟨(((((s.put 2 (.ptr c.1)).put 0 (r 4)).put 3 (.ptr a)).put
      4 (.scalar 0)).put 1 (.ptr a)).reg,s.heap.insert a v⟩
    have rd : s.heap.lookup c.1 = some r := acc.heap ▸ under acc.dis l
    have ev : push.exec s = some u := by
      simp +decide [push,Step.seqList,Step.exec,cur,rd,u,Store.put,a,v,Seed.Tape.row]
    have go : (push.toRoutine 8).Runs s u 15 (s.size+1) := (Step.sound _ _ ev).1
    have fresh : a ∉ s.heap := fresh_notMem_heap _
    have away := fresh
    rw [acc.heap,Finmap.mem_union,not_or] at away
    have new : a ∉ es.map Prod.fst := by rw [← List.mem_toFinset,← acc.keys]; exact away.1
    have more : Acc u (h.insert a v) f ((a,c)::es) := by
      refine ⟨?_,rows_disjoint_insert_left acc.dis away.2,?_,List.nodup_cons.mpr ⟨new,acc.nd⟩,
        ⟨by simp [u,Store.put],v,Finmap.lookup_insert _,?_⟩,?_⟩
      · change s.heap.insert a v = _
        rw [acc.heap,rows_insert_union away.2]
      · rw [keys_insert_eq,acc.keys,List.map_cons,List.toFinset_cons]
      · have eq : v 2 = s.reg 1 := by simp [v,Seed.Tape.row]
        rw [eq]
        exact acc.path.mono fun i m => Finmap.lookup_insert_of_ne _ (fun e => new (e ▸ m))
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨v,Finmap.lookup_insert _,by simp [v,Seed.Tape.row],by simp [v,Seed.Tape.row]⟩
      obtain ⟨z,lk,b,d⟩ := acc.rows x m
      exact ⟨z,(Finmap.lookup_insert_of_ne _ (fun (e : x.1 = a) => new (e ▸ (List.mem_map_of_mem m : x.1 ∈ es.map Prod.fst)))).trans lk,b,d⟩
    obtain ⟨t,g,ys,run,b,order⟩ := ih (s:=u) (by simpa +decide [u,Store.put] using tail) more
      (by simp +decide [u,Store.put,nil])
    have size : u.size = s.size+1 := keys_insert_card_of_notMem v fresh
    have ne : s.reg 0 ≠ s.reg 10 := cur ▸ diff
    exact ⟨t,g,ys,(whileNeq_step (g:=8) ne go run).mono (by rw [List.length_cons];omega)
      (by rw [List.length_cons];omega),b,by simp [order]⟩

theorem project_runs {base : Rows 10}
    (src : Path s.heap (s.reg 10) (s.reg 0) cs)
    (points : ∀ c ∈ cs, TaggedPointRow base c.1 c.2) :
    ∃ t g ads, project.Runs s t (26*cs.length+11) (s.size+cs.length) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ g.keys = ads.toFinset ∧ ads.Nodup ∧
      ads.length = cs.length ∧ Spine 2 g (t.reg 0) ads ∧
      t.reg 0 = Arena.front ads .nil ∧ PtCells base g (cs.map Prod.snd) ads := by
  let u := (s.put 8 .nil).put 1 .nil
  have init : Copy.init.Runs s u 3 s.size :=
    (Routine.seq_runs 8 (rClear_runs s 8) (rClear_runs (s.put 8 .nil) 1)).mono le_rfl
      (max_le le_rfl le_rfl)
  have empty : Acc u ∅ s.heap [] := by
    refine ⟨by simp [u,Store.put],fun _ m _ => Finmap.notMem_empty m,by simp,by simp,?_,by simp⟩
    change u.reg 1 = .nil; simp [u,Store.put]
  obtain ⟨v,h,es,go,a,order⟩ := loop_runs (cs:=cs) (s:=u) (by simpa +decide [u,Store.put] using src) empty (by simp [u,Store.put])
  simp only [List.map_nil,List.append_nil] at order
  have len : es.length = cs.length := by simpa using congrArg List.length order
  obtain ⟨t,g,rev,heap,dis,keys,path,fields,_⟩ := reverseSpine_runs 2 1 0 2 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a.heap a.dis a.keys a.nd a.path
  have sz := go.output_size
  have ini : u.size = s.size := rfl
  have out : es.reverse.map Prod.snd = cs := by simp [order]
  refine ⟨t,g,(es.map Prod.fst).reverse,(Routine.seq_runs 8 init (Routine.seq_runs 8 go rev)).mono
    (by rw [List.length_map,len];omega) (by omega),heap,dis,by simp [keys,a.keys],
    by simpa using a.nd,by simp [len],path,front path,?_⟩
  rw [← out,← List.map_reverse]
  apply Vertices.cells (w:=t.reg 0)
  · rw [List.map_reverse];exact path
  · intro x m
    obtain ⟨r,l,b,d⟩ := a.rows x (List.mem_reverse.mp m)
    obtain ⟨v,rd,same⟩ := fields _ _ l
    exact ⟨v,rd,(same 0 (by decide)).trans b,(same 1 (by decide)).trans d⟩
  exact out.symm ▸ points


end Tape

end DCH.Unified.Merger.PhysMergerWindow
