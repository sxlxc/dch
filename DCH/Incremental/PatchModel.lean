module

public import DCH.Incremental.PublishRecord
import Mathlib.Tactic

/-! Handle-level invariants for the three publications following a cut.
A surviving endpoint keeps its outer neighbor and acquires the inserted
point as its inner neighbor. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine RBTree RBNode Columns.TreeMachine BoundaryMachine
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

def Handle (ids : Finset ℕ) (read : Word → Nbr) (w : Word) : Option Nbr → Prop
  | none => w=.nil
  | some v => WindowErase.pointsAt ids w ∧ read w=v

theorem Handle.link {ids read w o} (hit : Handle ids read w o) : Links ids read w (o.map Merger.Neighbors.point) := by
  cases o with
  | none => exact hit
  | some v => exact ⟨hit.1,congrArg Merger.Neighbors.point hit.2⟩

theorem Handle.extend {ids read w o} (hit : Handle ids read w o) (a : ℕ) (v : Nbr) (miss : a∉ids) :
    Handle (insert a ids) (extendRead read a v) w o := by
  cases o with
  | none => exact hit
  | some q =>
    obtain ⟨⟨i,hi,rfl⟩,val⟩ := hit
    exact ⟨⟨i,Finset.mem_insert_of_mem hi,rfl⟩,(extend_agrees read v miss _ hi).trans val⟩

theorem selectedHandle {ids read h t} (c : Chain h ids read t) (side : Bool) (test : Nbr → Bool) {w}
    (selected : w=(pick side (test ∘ read) t).getD .nil) : Handle ids read w (boundary side test (contents read t)).1 := by
  rw [←pick_spec,selected]
  cases e : pick side (test ∘ read) t with
  | none => rfl
  | some x =>
    obtain ⟨v,hit,rfl⟩ := MutableQueries.pick_member t e
    exact ⟨All_def.mp c.index.references v hit,rfl⟩

def pivot (p : Point) (l r : Option Nbr) : Nbr := ⟨l.map Merger.Neighbors.point,p,r.map Merger.Neighbors.point⟩
def patched (side : Bool) (p : Point) (v : Nbr) : Nbr :=
  if side then ⟨v.prev,v.point,some p⟩ else ⟨some p,v.point,v.next⟩

def disjointEnds (l r : Option Nbr) := ∀ a∈l,∀ b∈r,a.point≠b.point

theorem end_separation {T S p} (rep : Incremental.Rep T S) (fresh : p∉S) :
    disjointEnds (endRecord true T p) (endRecord false T p) := by
  intro a ha b hb eq
  obtain ⟨av,al⟩ := (keep_best rep fresh true).1 a ha
  obtain ⟨bv,br⟩ := (keep_best rep fresh false).1 b hb
  have lt : key a<p.1 := ((keep_iff rep fresh true av).mp al).1
  have gt : p.1<key b := ((keep_iff rep fresh false bv).mp br).1
  exact (lt.trans gt).ne (congrArg Prod.fst eq)

theorem patches_eq {l r : Option Nbr} (sep : disjointEnds l r) (p : Point) :
    patches p l r=pivot p l r::((l.toList.map (patched true p))++(r.toList.map (patched false p))) := by
  cases l <;> cases r <;> simp_all [disjointEnds,patches,pivot,relink,patched,Ne.symm]

def patchTree (side : Bool) (p : Point) (t : Incremental.Tree) (o : Option Nbr) :=
  match o with | none => t | some v => (write t (patched side p v)).1

theorem patch_sequence (t : Incremental.Tree) (p : Point) (l r : Option Nbr) (sep : disjointEnds l r) :
    (writeMany (patches p l r) t).1=patchTree false p (patchTree true p ((write t (pivot p l r)).1) l) r := by
  rw [patches_eq sep]
  cases l <;> cases r <;> rfl

theorem patchTree_bound (t : Incremental.Tree) (p : Point) (side : Bool) (o : Option Nbr) (wf : t.WF order) :
    (patchTree side p t o).WF order ∧ (patchTree side p t o).size≤t.size+1 := by
  cases o with
  | none => exact ⟨wf,Nat.le_succ _⟩
  | some v =>
    have addr := write_spec wf (patched side p v)
    refine ⟨addr.1,?_⟩
    change (write t _).1.size≤t.size+1
    rw [←card_keys addr.1,write_keys wf,←card_keys wf]
    exact Finset.card_insert_le ..

end DCH.Incremental.NeighborPayload
