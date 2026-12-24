module
public import DCH.Unified.Merger.ColumnRay.PaddedCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def prefer (a b : Word) := if a = .nil then b else a
def choose (a b m c d : Word) := prefer a (prefer b (prefer m (prefer c d)))
def endpoint (back : Bool) (vs : List Loc) := if back then Direct.last vs else Direct.first vs

theorem first_append (l r : List Loc) :
    Direct.first (l++r) = prefer (Direct.first l) (Direct.first r) := by
  cases l <;> simp [Direct.first,front,DCH.Unified.JoinDelete.optPtr,prefer]
theorem last_append (l r : List Loc) :
    Direct.last (l++r) = prefer (Direct.last r) (Direct.last l) := by
  cases r using List.reverseRecOn with
  | nil => simp [Direct.last,DCH.Unified.JoinDelete.optPtr,prefer]
  | append_singleton r a =>
    rw [←List.append_assoc];simp [Direct.last,DCH.Unified.JoinDelete.optPtr,prefer]
theorem prefer_assoc (a b c : Word) : prefer (prefer a b) c = prefer a (prefer b c) := by
  by_cases e : a = .nil <;> simp [prefer,e]
theorem first_slot (a : Option Loc) : Direct.first a.toList = addr a := by cases a <;> rfl
theorem last_slot (a : Option Loc) : Direct.last a.toList = addr a := by cases a <;> rfl

variable {root l r : Word} {vs m : List Loc} {phi : ℕ} {o h : Rows} {g : Slots}
theorem payloadEnd (tree : ColumnTree root l r m phi o) (sub : CertRefine.Seed.Contains o h)
    (back : Bool) :
    let item := if back then r else l
    (item = .nil ∧ endpoint back m = .nil) ∨
      ∃ i row, item = .ptr i ∧ h.lookup i = some row ∧ row payloadField = endpoint back m := by
  obtain ⟨xs,model,entries',a,b⟩ := tree.unpack
  let it := if back then xs.getLast? else xs.head?
  have ptr : (if back then r else l) = optPtr (it.map Item.addr) := by
    cases back <;> simp [a,b,it,endWord]
  have val : it.map Item.payload =
      (if back then m.getLast? else m.head?).map (fun v => Word.ptr v.addr) := by
    have eq := congrArg (List.map Prod.snd) entries'
    simp only [entries,columns,List.map_map,Function.comp_def] at eq
    cases back <;> simp [it,←List.head?_map,←List.getLast?_map,eq]
  have endeq : endpoint back m = (it.map Item.payload).getD .nil := by
    rw [val];cases back <;>
      simp [endpoint,Direct.first,Direct.last,front,DCH.Unified.JoinDelete.optPtr] <;>
      first | cases m.head? <;> rfl | cases m.getLast? <;> rfl
  dsimp only
  rw [ptr,endeq]
  cases e : it with
  | none => exact .inl ⟨rfl,rfl⟩
  | some x =>
    have mem : x ∈ xs := by
      cases back
      · exact List.mem_of_mem_head? e
      exact List.mem_of_getLast? e
    obtain ⟨row,lk,pay⟩ := payload model mem
    exact .inr ⟨_,_,rfl,sub _ _ lk,pay⟩

theorem top (pad : Padding vs g.left m g.right) :
    Direct.last vs = choose (addr g.d) (addr g.c) (Direct.last m) (addr g.b) (addr g.a) ∧
    Direct.first vs = choose (addr g.a) (addr g.b) (Direct.first m) (addr g.c) (addr g.d) := by
  simp only [pad.parts,Slots.left,Slots.right,last_append,first_append,first_slot,last_slot,
    prefer_assoc,choose,and_self]

end DCH.Unified.Merger.ColumnRay.Exact
