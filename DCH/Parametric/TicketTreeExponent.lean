module

public import DCH.Parametric.TicketTreeSearch
import Mathlib.Tactic

/-! A coordinate and membership determine the exponent of a ticket already
in hand. Completeness of lookup is used only to identify the stored
value, so the caller reads one field and need not traverse the tree. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Kinetic
open scoped Classical

theorem At.read_named {h : Rows} {d : Directory} {b : TicketBook} (ok : At h d b)
    (one : Unique d b) {i : ℕ} (hi : i∈d.ids) {p : Point} (at_ : d.coord i=p) :
    d.read (.ptr i)=(toLex p,b.tag p) := by
  let s : Mem := ⟨![root d.tree,.nil,.nil,.nil,.nil,.nil,.scalar p.1,.nil,.scalar b.next,
    .nil,.nil,.nil,.nil,.scalar p.2,.scalar (Perturb.serialExponent 3 b.next),.nil],h⟩
  obtain ⟨t,_,_,_,_,res⟩ := find_runs (p:=p) s ok ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨n,rd⟩ := (show p∈b.domain from at_ ▸ one.named _ hi)
  rcases ok.located res with ⟨_,miss⟩|⟨a,mem,j,ptr,found,read⟩
  · rw [miss] at rd;contradiction
  · rw [ptr] at read
    have eq : d.coord a=d.coord i := by rw [at_,Directory.coord,read];rfl
    rw [←one.unique _ mem _ hi eq,read,TicketBook.tag,found]
    rfl

theorem At.exponent {h : ArenaRows} {d : Directory} {b : TicketBook}
    (ok : At (Arena.project h) d b) (one : Unique d b)
    {i : ℕ} (hi : i∈d.ids) {p : Point} (at_ : d.coord i=p) :
    ∃row,h.lookup i=some row ∧ row 3=.scalar (Perturb.serialExponent 3 (b.tag p)) := by
  have rd := ok.rows i hi
  rw [Arena.project_lookup,Directory.row,ok.read_named one hi at_] at rd
  obtain ⟨row,lk,val⟩ := Option.map_eq_some_iff.mp rd
  exact ⟨row,lk,congrFun val 3⟩

end DCH.Parametric.Outer.Catalog.TicketTree
