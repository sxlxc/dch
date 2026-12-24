module
public import DCH.Unified.Merger.TieBookWrapper.Remove
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {h f : Heap} {v z : Data} {S : Set Point} {name : Name} {p : Point}

def neighbors : Micro := .seqList [.clear 8,.read 10 2 2,.read 10 3 3,
  .ifEq 2 8 (.copy 3 5) .skip]
def detach : Code := .seq 8 (neighbors.toRoutine 8)
  (.seq 8 (poke 2 3 3) (.seq 8 (poke 3 2 2) (rFree 10)))

theorem detach_runs (x : Split s.heap h f) (book : Book v S name h (s.reg 5))
    (mp : p ∈ S) (ptr : s.reg 10 = .ptr (name p)) :
    ∃ t g, detach.Runs s t 16 s.size ∧ Split t.heap g f ∧
      Book v (S \ {p}) name g (t.reg 5) ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨n,b,l,mb,mn,out⟩ := book.remove mp
  let start := ((s.put 8 .nil).put 2 (optPtr b)).put 3 (optPtr n)
  let u := if optPtr b = .nil then start.put 5 (optPtr n) else start
  have ev : neighbors.exec s = some u := by
    have r2 : cell v p n b 2 = optPtr b := rfl
    have r3 : cell v p n b 3 = optPtr n := rfl
    cases b <;> simp +decide [neighbors,Step.exec,Step.seqList,ptr,x.read l,r2,r3,
      Store.put,u,start,optPtr]
  have go : (neighbors.toRoutine 8).Runs s u 8 s.size := (Step.sound _ _ ev).1
  have facts : u.heap = s.heap ∧ u.reg 2 = optPtr b ∧ u.reg 3 = optPtr n ∧ u.reg 8 = .nil ∧
      u.reg 5 = advance (s.reg 5) n b ∧ u.reg 10 = .ptr (name p) ∧
      u.reg 0 = s.reg 0 ∧ u.reg 9 = s.reg 9 := by
    cases b <;> simp +decide [u,start,Store.put,optPtr,advance,ptr]
  obtain ⟨heap,l2,l3,nil,head,id',r0,r9⟩ := facts
  obtain ⟨y,one,a,reg⟩ := poke_runs (s:=u) (heap.symm ▸ x) 3 l2 l3 nil mb
  obtain ⟨j,two,c,reg'⟩ := poke_runs (s:=y) (i:=3) (k:=2) (n:=n) (w:=optPtr b) a 2
    (reg ▸ l3) (reg ▸ l2) (reg ▸ nil) (by intro i e; rw [← Finmap.mem_keys,updField_keys];exact mn i e)
  have live : name p ∈ updField (updField h b 3 (optPtr n)) n 2 (optPtr b) := by
    rw [← Finmap.mem_keys,updField_keys,updField_keys]; exact Finmap.mem_of_lookup_eq_some l
  have cur : j.reg 10 = .ptr (name p) := by rw [reg',reg,id']
  have free := rFree_runs j 10 cur (by rw [c.eq];exact Finmap.mem_union.mpr (.inl live))
  have su := go.output_size
  have sy := one.output_size
  have sj := two.output_size
  refine ⟨_,_,(Routine.seq_runs 8 go (Routine.seq_runs 8 one
    (Routine.seq_runs 8 two free))).mono le_rfl (by omega),c.erase live,?_,?_,?_⟩
  all_goals simp only [reg',reg,head,r0,r9]
  exact out

def redirect : Micro := .seqList [.write 10 1 3,.write 10 4 4]

theorem redirect_runs (x : Split s.heap h f) {w : Word} (book : Book v S name h w)
    (mp : p ∈ S) (ptr : s.reg 10 = .ptr (name p))
    (inner : s.reg 3 = .ptr (z p).inner) (side : s.reg 4 = bit (z p).side)
    (base : (z p).base = (v p).base) (same : ∀ q ∈ S, q ≠ p → z q = v q) :
    ∃ t g, (redirect.toRoutine 8).Runs s t 3 s.size ∧ Split t.heap g f ∧
      Book z S name g w ∧ t.reg = s.reg ∧ g.keys = h.keys := by
  obtain ⟨n,b,l⟩ := book.read mp
  let t : Mem := ⟨s.reg,s.heap.insert (name p) (cell z p n b)⟩
  have update : Function.update (Function.update (cell v p n b) 1 (.ptr (z p).inner))
      4 (bit (z p).side) = cell z p n b := by
    funext i;fin_cases i <;> first | rfl | exact congrArg Word.ptr base.symm
  have ev : redirect.exec s = some t := by
    simp [redirect,Step.seqList,Step.exec,ptr,x.read l,inner,side,update,t]
  have mem := Finmap.mem_of_lookup_eq_some l
  exact ⟨t,_,(Step.sound _ _ ev).1,x.insert (fun m => x.sep _ mem m) _,
    book.redirect mp l same,rfl,by rw [keys_insert_eq,Finset.insert_eq_of_mem mem]⟩

end DCH.Unified.Merger.TieBookWrapper
