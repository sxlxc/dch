module
public import DCH.Unified.Merger.TieBookWrapper.Emit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

def loop : Code := repeatWhileNeq 1 8 8 iteration
def publish : Code := .seq 8 reverseTape loop

variable {d : Directory} {s : Mem} {a b f : Heap} {name : Name} {xs ys : List Point}
  {v : Data} {S : Set Point}

theorem loop_runs (scan : Scan v d s f S name xs ys) (nd : xs.Nodup)
    (new : ∀ p ∈ xs, p ∉ S) (base : ∀ p ∈ xs, (v p).base = d.base p) :
    ∃ t m, loop.Runs s t (38*xs.length+1) (s.size+2*xs.length) ∧
      Scan v d t f (S ∪ ↑xs.toFinset) m [] (xs.reverse ++ ys) ∧
      t.reg 9 = s.reg 9 ∧ ∀ q ∈ S, m q = name q := by
  induction xs generalizing S name s ys with
  | nil =>
    obtain ⟨_,_,_,_,_,_,tape,_⟩ := scan.parts
    exact ⟨s,name,whileNeq_done (tape.nil.1.trans scan.nil.symm),by simpa using scan,rfl,fun _ _ => rfl⟩
  | cons p xs ih =>
    obtain ⟨u,m,go,step,ne,e,keep⟩ := iteration_runs scan (new p (.head _)) (base p (.head _))
    obtain ⟨fr,n⟩ := List.nodup_cons.mp nd
    have fresh (q) (mq : q ∈ xs) : q ∉ insert p S := by
      rw [Set.mem_insert_iff,not_or]
      exact ⟨fun eq => fr (eq ▸ mq),new q (.tail _ mq)⟩
    obtain ⟨t,g,r,y,f9,k⟩ := ih step n fresh (fun q mq => base q (.tail _ mq))
    have su := go.output_size
    have sets : insert p S ∪ (↑xs.toFinset : Set Point) = S ∪ ↑(p::xs).toFinset := by
      ext; simp; tauto
    rw [sets] at y
    exact ⟨t,g,(whileNeq_step (g:=8) ne go r).mono (by rw [List.length_cons];omega)
      (by rw [List.length_cons];omega),by simpa using y,f9.trans e,
      fun q mq => (k q (Set.mem_insert_of_mem _ mq)).trans (keep q mq)⟩

structure Published (v : Data) (d : Directory) (s : Mem) (f : Heap)
    (S : Set Point) (m : Name) (xs : List Point) : Prop where
  rows : ∃ b o, Split s.heap b (o ∪ f) ∧ o.Disjoint f ∧ Book v S m b (s.reg 5) ∧
    Public d m o (s.reg 0) xs

theorem publish_runs (x : Split s.heap a (b ∪ f)) (bf : b.Disjoint f)
    (q : Tape v a (s.reg 0) xs) (book : Book v S name b (s.reg 5))
    (nd : xs.Nodup) (new : ∀ p ∈ xs, p ∉ S) (base : ∀ p ∈ xs, (v p).base = d.base p) :
    ∃ t m, publish.Runs s t (47*xs.length+7) (s.size+2*xs.length) ∧
      Published v d t f (S ∪ ↑xs.toFinset) m xs ∧ t.reg 9 = s.reg 9 ∧
      ∀ q ∈ S, m q = name q := by
  obtain ⟨u,g,go,y,tape,e,z,bh,top⟩ := reverse_runs x q
  have init : Scan v d u f S name xs.reverse [] := by
    refine ⟨⟨g,b,∅,by simpa using y,by simpa using bf,emptySep _,tape,by rw [bh];exact book,
      by rw [e];exact Public.empty ..⟩,by simp,z⟩
  obtain ⟨t,m,run,done,r,stable⟩ := loop_runs init (List.nodup_reverse.mpr nd)
    (by simpa using new) (by simpa using base)
  simp only [List.toFinset_reverse,List.reverse_reverse,List.append_nil,List.length_reverse] at run done
  obtain ⟨a',b',o',sp,sep,ofr,empty,bk,out⟩ := done.parts
  have sz := go.output_size
  refine ⟨t,m,(Routine.seq_runs 8 go run).mono (by omega) (by omega),
    ⟨b',o',⟨?_,sep⟩,ofr,bk,out⟩,r.trans top,stable⟩
  rw [sp.eq,empty.nil.2,Finmap.empty_union]

end DCH.Unified.Merger.TieBookWrapper
