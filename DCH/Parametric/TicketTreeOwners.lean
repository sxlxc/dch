module

public import DCH.Parametric.TicketTreeBind
import Mathlib.Tactic

/-! Use the same coordinate index for live owners and tickets. A later
insertion changes the primary handle for that coordinate alone. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


variable {d e : Directory} {b : TicketBook} {h frame k : ArenaRows}
  {p : Point} {s t : Full} {owners : LineMap.Table} {addr : Address → ℕ}

def Matches (d : Directory) (owners : LineMap.Table) (addr : Address → ℕ) : Prop :=
  ∀ p i, owners.find? (toLex p)=some i →
    ∃ j∈d.ids, d.coord j=p ∧ d.owner j=.ptr (addr i)

theorem matches_empty (addr : Address → ℕ) : Matches empty ∅ addr := by
  intro p i h
  change none=some i at h
  contradiction

theorem Matches.extend (links : Matches d owners addr)
    (out : Output h frame t d b p k e) : Matches e owners addr := by
  intro q i rd
  obtain ⟨j,m,eq,v⟩ := links q i rd
  exact ⟨j,(out.survives j m).1,(out.coord m).trans eq,(out.linked j m).trans v⟩

theorem Matches.publish (links : Matches d owners addr) {a} (key : d.coord a=p) (ma : a∈d.ids)
    (i : Address) (after : Address → ℕ)
    (stable : ∀ q j, q≠p → owners.find? (toLex q)=some j → after j=addr j) :
    Matches (d.bind a (.ptr (after i))) (LineMap.write owners p i).ret after := by
  intro q j rd
  rw [LineMap.read_write] at rd
  split at rd
  next eq =>
    obtain rfl := Option.some.inj rd
    exact ⟨a,ma,key.trans eq.symm,Function.update_self ..⟩
  next ne =>
    obtain ⟨l,m,same,slot⟩ := links q j rd
    have diff : l≠a := by intro e;subst l;exact ne (same.symm.trans key)
    exact ⟨l,m,same,(Function.update_of_ne diff ..).trans
      (slot.trans (congrArg Word.ptr (stable _ _ ne rd).symm))⟩

def setOwner : Ops := (Atom.write 18 2 1).code

theorem set_runs {i} (rep : Local h s d b) (union : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (m : i∈d.ids) (ptr : s.reg 18=.ptr i) (w : Word) (src : s.reg 1=w) :
    ∃ t k, setOwner.Runs s t 1 s.size ∧ t.reg=s.reg ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ k.keys=h.keys ∧ Local k t (d.bind i w) b := by
  have live := rep.model.areaKeys (Finset.mem_union_left (names d.tree) m)
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp live
  let k := patch h i row w
  let t : Full := ⟨s.reg,k ∪ frame⟩
  have ev : (Atom.write 18 2 1).exec s=some t := by
    simp [Atom.exec,ptr,union,Finmap.lookup_union_left live,rd,src,Finmap.insert_union,t,k,patch]
  have eq : k.keys=h.keys := patch_keys rd w
  refine ⟨t,k,(Atom.sound ev).1,rfl,rfl,?_,eq,rep.bound m rd w t rfl⟩
  intro j hj;exact dis j (show j∈h.keys by rw [←eq];exact hj)

end DCH.Parametric.Outer.Catalog.TicketTree
