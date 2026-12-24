module

public import DCH.Parametric.TicketTreePool
public import DCH.Hull.ChartEpochTicket
import Mathlib.Tactic

/-! Relate primary insertion numbers to the actual roster rows.
Reinsertion replaces the current owner and preserves all older addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {σ : Type} {opsM : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec opsM rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a : Tagged hs hp j} {v : Roster.Image a} {h k frame : Rows 6}
  {d e : TicketTree.Directory} {p : Point} {addr : Address → ℕ}

/-- Physical addresses for primary insertions, including tombstones. -/
structure Locations (a : Tagged hs hp j) (v : Roster.Image a) (addr : Address → ℕ) : Prop where
  below : ∀ q i,a.data.owners.find? (toLex q)=some i → i<a.data.count
  read : ∀ i q,a.data.frame.read i=some q → addr i∈v.live ∧ v.values (addr i)=q

theorem Locations.hit (ok : Locations a v addr) (p : Point) (mem : p∈a.data.live) :
    let i := (TicketTree.target a p mem).val.1
    addr i∈v.live ∧ v.values (addr i)=p := by
  let r := TicketTree.target a p mem
  have pos : a.data.frame.epoch.head.directory.cells r.val.1=some r.val.2 := r.property.1
  have live : r.val.2.live=true := r.property.2.1
  have line : r.val.2.line=p := r.property.2.2
  apply ok.read
  change a.data.frame.read r.val.1=some p
  simp [Frame.read,Directory.lineAt,pos,live,line]

theorem add_index (a : Tagged hs hp j) (p : Point) (big room fresh) :
    let z := a.add p big room fresh
    z.ret.data.count=a.data.count+1 ∧
    z.ret.data.owners=(LineMap.write a.data.owners p a.data.count).ret ∧
    ∀ i,z.ret.data.frame.read i=if i=a.data.count then some p else a.data.frame.read i := by
  let f := (a.data.rebase (a.book.intern_ok p).1).frame
  have r := f.add_read p big room fresh
  have id_ : (f.add p big room fresh).data.primary.address=a.data.count :=
    r.1.trans a.data.numbered
  refine ⟨(f.add p big room fresh).count,?_,?_⟩
  · rw [←id_];rfl
  · rw [←id_];exact r.2.2

theorem Locations.add (ok : Locations a v addr) (p : Point) (big room fresh)
    {z : Roster.Image (a.add p big room fresh).ret} {idx}
    (order : z.live=idx::v.live) (values : z.values=Function.update v.values idx p)
    (miss : idx∉v.live) :
    Locations (a.add p big room fresh).ret z (Function.update addr a.data.count idx) := by
  obtain ⟨count,table,read⟩ := add_index a p big room fresh
  constructor
  · intro q i entry
    rw [table,LineMap.read_write] at entry
    rw [count]
    split at entry
    · obtain rfl := Option.some.inj entry;exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ok.below q i entry)
  · intro i q entry
    rw [read] at entry
    rw [order,values]
    split at entry
    next eq =>
      obtain rfl := Option.some.inj entry
      rw [eq,Function.update_self,Function.update_self];exact ⟨.head _,rfl⟩
    next ne =>
      obtain ⟨m,value⟩ := ok.read i q entry
      have old : addr i≠idx := fun eq => miss (eq ▸ m)
      rw [Function.update_of_ne ne,Function.update_of_ne old]
      exact ⟨.tail _ m,value⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
