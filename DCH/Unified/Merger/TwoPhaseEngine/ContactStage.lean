module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactDivider
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open CertRefine
open DCH.Unified.JoinDelete (keys_insert_card_of_notMem)
def portData (s : State) (q : Exact.Query) :=
  s.reg (port 16) = .ptr q.a.cache ∧ s.reg (port 17) = .ptr q.b.cache ∧
  s.reg (port 18) = .ptr q.c.cache ∧ s.reg (port 19) = .ptr q.d.cache

def stage (east : Bool) : Step R_tp 10 := .seqList [
  .read (port (if east then 18 else 16)) 6 (port 20),
  .read (port (if east then 17 else 19)) 6 (port 21),
  .read (port 20) 5 (slot (Emit.source 0)),
  .copy (slot (Emit.source 0)) (slot (Emit.source 8)),
  .read (port 21) 5 (slot (Emit.source 1)),
  .copy (slot (Emit.source 1)) (slot (Emit.source 9)),
  .const 1 (port 22),.alloc (slot (Emit.source 2)),.write (slot (Emit.source 2)) 0 (port 22),
  .write (slot (Emit.source 2)) 1 (port 16),.write (slot (Emit.source 2)) 2 (port 17),
  .write (slot (Emit.source 2)) 3 (port 18),.write (slot (Emit.source 2)) 4 (port 19)]

def sepAddr (s : State) := s.heap.keys.sup Nat.succ

def staged (s : State) (east : Bool) (q : Exact.Query) :=
  let p := firstNode east q
  let d := lastNode east q
  let v := ((s.put (port 20) (.ptr p.addr)).put (port 21) (.ptr d.addr))
  let w := (((v.put (slot (Emit.source 0)) (.ptr p.node)).put (slot (Emit.source 8)) (.ptr p.node)).put
    (slot (Emit.source 1)) (.ptr d.node)).put (slot (Emit.source 9)) (.ptr d.node)
  let r := (w.put (port 22) (.scalar 1)).put (slot (Emit.source 2)) (.ptr (sepAddr s))
  (⟨r.reg,s.heap.insert (sepAddr s) (divider q)⟩ : State)

theorem stage_runs (data : portData s q) (a : Node s.heap (firstNode east q))
    (b : Node s.heap (lastNode east q)) :
    ((stage east).toRoutine (port 27)).Runs s (staged s east q) 25 (s.size+1) := by
  obtain ⟨⟨_,lc,la⟩,_,lr,ln⟩ := a
  obtain ⟨⟨_,rc,ra⟩,_,rr,rn⟩ := b
  obtain ⟨i,j,k,l⟩ := data
  have left : s.reg (port (if east then 18 else 16)) = .ptr (firstNode east q).cache := by
    cases east;exact i;exact k
  have right : s.reg (port (if east then 17 else 19)) = .ptr (lastNode east q).cache := by
    cases east;exact l;exact j
  refine (Step.sound _ _ ?_).1
  have ne : port (if east then 17 else 19) ≠ port 20 := by cases east <;> decide
  simp +decide [ne,stage,Step.seqList,Step.exec,Store.put,staged,sepAddr,divider,left,right,
    lc,la,lr,ln,rc,ra,rr,rn,i,j,k,l]
  congr 3
  funext x;fin_cases x <;> rfl

theorem staged.keep (s : State) (east : Bool) (q : Exact.Query) :
    Seed.Contains s.heap (staged s east q).heap :=
  Divide.include_insert (show sepAddr s ∉ s.heap from FingerTree24Mut.fresh_notMem_heap _) _

theorem staged.size (s : State) (east : Bool) (q : Exact.Query) :
    (staged s east q).size = s.size + 1 :=
  FingerTree24Mut.keys_insert_card_of_notMem (divider q) (show sepAddr s ∉ s.heap from FingerTree24Mut.fresh_notMem_heap _)

theorem staged.fields (s : State) (east : Bool) (q : Exact.Query) :
    let u := staged s east q
    saved u (Emit.source 0) = .ptr (firstNode east q).node ∧
    saved u (Emit.source 1) = .ptr (lastNode east q).node ∧
    saved u (Emit.source 2) = .ptr (sepAddr s) ∧
    saved u (Emit.source 8) = .ptr (firstNode east q).node ∧
    saved u (Emit.source 9) = .ptr (lastNode east q).node ∧
    (∀ i, i ≠ Emit.source 0 → i ≠ Emit.source 1 → i ≠ Emit.source 2 →
      i ≠ Emit.source 8 → i ≠ Emit.source 9 → saved u i = saved s i) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
      [staged,Fusion.reg_saved,Store.put]
  · simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
      [staged,Fusion.reg_saved,Store.put]
  · simp [staged,Fusion.reg_saved,Store.put]
  · simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
      [staged,Fusion.reg_saved,Store.put]
  · simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
      [staged,Fusion.reg_saved,Store.put]
  intro i a b c d e
  have dif {i j : Fin R_core} (h : i ≠ j) : slot i ≠ slot j :=
    fun eq => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  simp only [Fusion.reg_saved,staged,Store.put,Function.update_of_ne (dif a),
    Function.update_of_ne (dif b),Function.update_of_ne (dif c),
    Function.update_of_ne (dif d),Function.update_of_ne (dif e),
    Function.update_of_ne (apart _ _)]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
