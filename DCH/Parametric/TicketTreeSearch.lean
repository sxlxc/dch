module

public import DCH.Parametric.TicketTreeOwners
public import DCH.Parametric.EpochQueryFields
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! The live owner lookup uses the ticket tree. The enlarged record
width and saved registers do not add any temporary rows. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


open Primal.Physical.SecondaryEpoch (project)
open RecordFields
variable {b : TicketBook} {d : Directory} {p : Point} {i : Address}
  {owners : LineMap.Table} {addr : Address → ℕ}

def search : Ops := routine (find.bank 7) 2

theorem stable_find : Stable find :=
  (script_stable _ _).seq (((script_stable hop 0).loop _ _).seq (script_stable _ _) _) _

theorem locate_match {w} (rep : At h d b) (one : Unique d b)
    (links : Matches d owners addr) (target : owners.find? (toLex p)=some i)
    (res : result d.ids d.read w (query d.read (toLex p) d.tree)) :
    ∃ a∈d.ids,w=.ptr a ∧ d.coord a=p ∧ d.owner a=.ptr (addr i) := by
  obtain ⟨j,m,key,owner⟩ := links p i target
  obtain ⟨n,rd⟩ := (show p∈b.domain from key ▸ one.named _ m)
  rcases rep.located res with ⟨_,miss⟩|⟨a,ma,_,ptr,_,read⟩
  · rw [miss] at rd;contradiction
  · have eq : d.coord a=d.coord j := by rw [ptr] at read;rw [key,Directory.coord,read];rfl
    exact ⟨a,ma,ptr,eq.trans key,(one.unique a ma j m eq).symm ▸ owner⟩

theorem search_runs (s : Full) (rep : At (Arena.project s.heap) d b)
    (input : Input (low s).base b d p)
    (one : Unique d b) (links : Matches d owners addr) (target : owners.find? (toLex p)=some i) :
    ∃ t a,search.Runs s t (fee d.tree.depth+9) s.size ∧ t.heap=s.heap ∧
      t.reg 0=root d.tree ∧ t.reg 5=.ptr a ∧ a∈d.ids ∧ d.coord a=p ∧ d.owner a=.ptr (addr i) ∧
      t.reg 16=s.reg 16 ∧ t.reg 17=s.reg 17 ∧ t.reg 19=s.reg 19 := by
  let z := project s
  obtain ⟨a,go,heap,end_,_,res⟩ := find_runs (Store.base (K:=7) z) rep input
  obtain ⟨u,live,at_,key,slot⟩ := locate_match rep one links target res
  have wrapped := find.bank_runs (Store.extra (K:=7) z) go
  rw [Store.extend_base] at wrapped
  have full := Stable.runs (stable_find.bank 7) (Arena.metadata s.heap) wrapped
  dsimp only [z] at full
  rw [Primal.Physical.SecondaryEpoch.restore] at full
  have sz : ((project s).base (K:=7)).size=s.size := by simp [project,Store.size,Store.base]
  refine ⟨_,u,full.mono le_rfl sz.le,?_,?_,?_,live,key,slot,?_,?_,?_⟩
  · change RecordFields.heap (Arena.metadata s.heap) a.heap=_
    rw [heap]
    exact Arena.heap_project _
  · change (Store.base (K:=7) (a.extend (Store.extra (K:=7) z))).reg 0=_
    rw [Store.base_extend];exact end_.rt
  · change (Store.base (K:=7) (a.extend (Store.extra (K:=7) z))).reg 5=_
    rw [Store.base_extend];exact at_
  all_goals
    have saved (j : Fin 7) : (a.extend (Store.extra (K:=7) z)).reg (Fin.natAdd 16 j) = z.reg (Fin.natAdd 16 j) := by simp [Store.extend,Store.extra]
    first | exact saved 0 | exact saved 1 | exact saved 3

end DCH.Parametric.Outer.Catalog.TicketTree
