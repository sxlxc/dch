module
public import DCH.Unified.Merger.TieBookWrapper.Push
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

def emit : Micro := .seqList [.alloc 6,.write 6 0 2,.write 6 1 0,.write 6 3 5,.copy 6 0]
def iteration : Code := .seq 8 (pop.toRoutine 8) (.seq 8 push (emit.toRoutine 8))

variable {d : Directory} {s : Mem} {o a b f : Heap} {name : Name} {xs ys : List Point}
  {p : Point} {v : Data} {S : Set Point}

theorem emit_runs (x : Split s.heap o f) (out : Public d name o (s.reg 0) ys)
    (base : s.reg 2 = .ptr (d.base p)) (loc : s.reg 5 = .ptr (name p)) :
    ∃ t g, (emit.toRoutine 8).Runs s t 9 (s.size+1) ∧ Split t.heap g f ∧
      Public d name g (t.reg 0) (p::ys) ∧ t.reg 1 = s.reg 1 ∧ t.reg 5 = s.reg 5 ∧
      t.reg 8 = s.reg 8 ∧ t.reg 9 = s.reg 9 := by
  let i := s.heap.keys.sup Nat.succ
  let r := mkRow (.ptr (d.base p)) (s.reg 0) .nil (.ptr (name p)) .nil .nil .nil .nil .nil .nil
  let t : Mem := ⟨((s.put 6 (.ptr i)).put 0 (.ptr i)).reg,s.heap.insert i r⟩
  have ev : emit.exec s = some t := by
    simp +decide [emit,Step.seqList,Step.exec,Store.put,t,i,base,loc]
    congr 1;funext j;fin_cases j <;> rfl
  obtain ⟨fr,nf⟩ := x.fresh (fresh_notMem_heap _)
  refine ⟨t,_,(Step.sound _ _ ev).1,x.insert nf r,?_,?_,?_,?_,?_⟩
  · obtain ⟨ids,k,n,q⟩ := out.rows
    have fresh : i ∉ ids := by rw [← List.mem_toFinset,← k]; exact fr
    refine ⟨i::ids,by rw [keys_insert_eq,k,List.toFinset_cons],List.nodup_cons.mpr ⟨fresh,n⟩,
      by simp [t,Store.put],r,Finmap.lookup_insert _,rfl,rfl,?_⟩
    apply transport q (fun _ _ => rfl)
    intro j z l
    have ne : j ≠ i := fun e => fresh (e ▸ List.mem_toFinset.mp (k ▸ Finmap.mem_of_lookup_eq_some l))
    exact (Finmap.lookup_insert_of_ne _ ne).trans l
  all_goals simp +decide [t,Store.put]

structure Scan (v : Data) (d : Directory) (s : Mem) (f : Heap)
    (S : Set Point) (name : Name) (xs ys : List Point) : Prop where
  parts : ∃ a b o, Split s.heap a (b ∪ (o ∪ f)) ∧ b.Disjoint (o ∪ f) ∧ o.Disjoint f ∧
    Tape v a (s.reg 1) xs ∧ Book v S name b (s.reg 5) ∧ Public d name o (s.reg 0) ys
  seen : ∀ q ∈ ys, q ∈ S
  nil : s.reg 8 = .nil

theorem iteration_runs (scan : Scan v d s f S name (p::xs) ys) (new : p ∉ S)
    (base : (v p).base = d.base p) :
    ∃ t name', iteration.Runs s t 36 (s.size+2) ∧ Scan v d t f (insert p S) name' xs (p::ys) ∧
      s.reg 1 ≠ s.reg 8 ∧ t.reg 9 = s.reg 9 ∧ ∀ q ∈ S, name' q = name q := by
  obtain ⟨a,b,o,x,bf,ofr,tape,book,out⟩ := scan.parts
  obtain ⟨u,g,one,y,tail,l,ne,e0,e5,e8,e9⟩ := pop_runs x tape
  obtain ⟨sp,gf⟩ := y.swap bf
  rw [← e5] at book
  obtain ⟨z,h,m,two,r,bk,loc,keep,f0,f1,f2,f8,f9⟩ := push_runs sp book l new (e8.trans scan.nil)
  obtain ⟨op,hf,gf'⟩ := r.rotate gf ofr
  rw [← e0,← f0] at out
  obtain ⟨t,o',three,rr,pub,g1,g5,g8,g9⟩ :=
    emit_runs op (out.change (name':=m) (fun q mq => keep q (scan.seen q mq)))
      (f2.trans (l.base.trans (congrArg Word.ptr base))) loc
  obtain ⟨hh,oo⟩ := rr.swap hf
  obtain ⟨aa,bb,cc⟩ := hh.rotate oo gf'
  have su := one.output_size
  have sz := two.output_size
  refine ⟨t,m,(Routine.seq_runs 8 one (Routine.seq_runs 8 two three)).mono le_rfl (by omega),
    ⟨⟨_,_,_,aa,bb,cc,by rw [g1,f1];exact tail,by rw [g5];exact bk,pub⟩,?_,g8.trans f8⟩,
    by rw [scan.nil];exact ne,g9.trans (f9.trans e9),keep⟩
  intro q mq
  exact (List.mem_cons.mp mq).elim (fun e => e.symm ▸ Set.mem_insert p S)
    (fun h => Set.mem_insert_of_mem _ (scan.seen q h))

end DCH.Unified.Merger.TieBookWrapper
