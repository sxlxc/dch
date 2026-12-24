module
public import DCH.Unified.Merger.DisjointCoreWindow.DeliverRouted
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Reanchor

open FingerTree24Mut (Step)

open TieBookWrapper (bit)

def revised (b : BoundRec) (lost : Bool) (v : Loc) (l : Line) : BoundRec :=
  ⟨b.addr,if lost then .inverted else b.kind,v,some l⟩

/-- The bound and its line keep their addresses. The new vertex is read
through the cache backlink. The exclusive stop is left in field 3. -/
def patch : Step 124 10 := .seqList [
  .read 0 2 8,.read 1 6 9,.const 1 7,.ifEq 6 7 (.const 3 7) (.read 0 0 7),
  .write 8 0 2,.write 8 1 3,.write 8 2 4,.write 8 3 5,.write 8 4 10,
  .write 0 0 7,.write 0 1 1,.write 0 4 9]

structure Ports (s : ArchivePath.State) (b : BoundRec) (v : Loc) (l : Line) (lost : Bool) : Prop where
  pos : s.reg 0 = .ptr b.addr
  vertex : s.reg 1 = .ptr v.cache
  left : s.reg 2 = .ptr l.a.cache
  right : s.reg 3 = .ptr l.b.cache
  hit : s.reg 4 = optPtr (l.hitA.map Loc.cache)
  last : s.reg 5 = optPtr (l.hitB.map Loc.cache)
  route : s.reg 10 = optPtr l.route
  flag : s.reg 6 = bit lost

variable {s : ArchivePath.State} {b : BoundRec} {v : Loc} {l old : Line} {lost : Bool}
  {h f : Heap} {stop : Word}

theorem line_change (l old : Line) :
    Function.update (Function.update (Function.update (Function.update (Function.update (lineRow old)
      0 (.ptr l.a.cache)) 1 (.ptr l.b.cache)) 2 (optPtr (l.hitA.map Loc.cache)))
        3 (optPtr (l.hitB.map Loc.cache))) 4 (optPtr l.route) = lineRow l := by
  funext i;fin_cases i <;> rfl

theorem bound_change (line : b.line = some old) (addr : l.addr = old.addr) (lost : Bool)
    (v : Loc) (stop : Word) :
    Function.update (Function.update (Function.update (boundRow b stop)
      0 (.scalar (if lost then 3 else b.kind.code))) 1 (.ptr v.cache)) 4 (.ptr v.addr) =
      boundRow (revised b lost v l) stop := by
  funext i;fin_cases i <;> try rfl
  · cases lost <;> rfl
  simp [boundRow,revised,line,addr]

def patched (h : Heap) (b : BoundRec) (lost : Bool) (v : Loc) (l : Line) (stop : Word) :=
  (h.insert l.addr (lineRow l)).insert b.addr (boundRow (revised b lost v l) stop)

theorem patch_exec (ports : Ports s b v l lost) (line : b.line = some old)
    (addr : l.addr = old.addr) (diff : b.addr ≠ l.addr)
    (rd : s.heap.lookup b.addr = some (boundRow b stop))
    (ln : s.heap.lookup l.addr = some (lineRow old))
    (cache : ∃ row, s.heap.lookup v.cache = some row ∧ row 6 = .ptr v.addr) :
    ∃ t, patch.exec s = some t ∧ t.heap = patched s.heap b lost v l stop := by
  obtain ⟨row,lk,back⟩ := cache
  have link : boundRow b stop 2 = .ptr l.addr := by simp [boundRow,line,addr,optPtr]
  have kind : boundRow b stop 0 = .scalar b.kind.code := rfl
  let t := ((s.put 8 (.ptr l.addr)).put 9 (.ptr v.addr)).put 7
    (.scalar (if lost then 3 else b.kind.code))
  refine ⟨⟨t.reg,patched s.heap b lost v l stop⟩,?_,rfl⟩
  have upd := bound_change line addr lost v stop
  have ne : (0 : ℝ) ≠ 1 := zero_ne_one
  cases lost <;> simp at upd <;> simp +decide [patch,Step.seqList,Step.exec,Store.put,t,patched,ports.pos,
    ports.vertex,ports.left,ports.right,ports.hit,ports.last,ports.route,ports.flag,bit,rd,ln,lk,back,link,
    kind,ne,Finmap.lookup_insert_of_ne _ diff,line_change,upd]

end Reanchor
end DCH.Unified.Merger.DisjointCoreWindow
