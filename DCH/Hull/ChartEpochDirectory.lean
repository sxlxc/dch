module

public import DCH.Hull.ChartEpochAddresses
import Mathlib.Tactic

/-! The six-field ticket directory and the live roster can share the
epoch's arena. A ticket issue extends the release list, an insertion
publishes the exact newly allocated row, and deletion preserves the
ticket for a future use of the same coordinate. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a : Tagged hs hp j} {h k frame : Rows 6} {v : Image a}
  {H : Header K} {ticket : ℕ} {r : Row} {s u : Memory K 6}
  {addr : Address → ℕ} {p : Point} {d e : TicketTree.Directory}

structure Indexed (v : Image a) (addr : Address → ℕ) (h : Rows 6)
    (d : TicketTree.Directory) (book : TicketBook) : Prop where
  index : TicketTree.At (Arena.project h) d book
  unique : TicketTree.Unique d book
  matches_ : TicketTree.Matches d a.data.owners addr
  separate : ∀i∈v.live,i∉d.area
  names : Registry.Locations _ v addr

theorem Indexed.locate {b : TicketBook} (ok : Indexed v addr h d b) (active : ticket∈d.ids) :
    (∃r,h.lookup ticket=some r) ∧ ticket∉v.live := by
  have inside : ticket∈d.area := Finset.mem_union_left _ active
  exact ⟨Finmap.mem_iff.mp (ok.index.areaKeys inside),fun miss => ok.separate _ miss inside⟩

theorem Indexed.insert {big room fresh} {z : Image (a.add p big room fresh).ret}
    (ok : Indexed v addr h d (a.book.intern p).ret)
    (heap : s.heap=h ∪ frame) (active : ticket∈d.ids) (coord : d.coord ticket=p)
    (read : h.lookup ticket=some r) (step : Bound H v p s h ticket r z u k scope) :
    Indexed z (assignAddress a addr s) k (d.bind ticket (.ptr (s.heap.keys.sup Nat.succ)))
      (a.add p big room fresh).ret.book := by
  have absent (i) (hi : i∈d.area) : i∉z.live := by
    have inside : i∈s.heap.keys := by
      rw [heap,Finmap.keys_union]
      exact Finset.mem_union_left _ (ok.index.areaKeys hi)
    have ne : i≠s.heap.keys.sup Nat.succ := Nat.ne_of_lt (Finset.le_sup (f:=Nat.succ) inside)
    rw [step.order]
    exact mt List.mem_cons.mp (not_or.mpr ⟨ne,fun m => ok.separate _ m hi⟩)
  refine ⟨?_,⟨ok.unique.named,ok.unique.unique⟩,
    locations_publish ok.names step ok.matches_ coord active,fun i m hi => absent i hi m,
    locations_insert ok.names step⟩
  obtain ⟨t,own,before,_,eq,_⟩ := step.added
  have original := ok.index.move (k:=own) (fun i hi => before.untouched i (absent i hi))
  have same : own.lookup ticket=some r :=
    (before.untouched _ (absent _ (Finset.mem_union_left _ active))).trans read
  rw [eq]
  exact original.bound active same _

theorem Indexed.erase {big live} {z : Image (a.erase p big live).ret}
    (ok : Indexed v addr h d a.book)
    (step : Erased H v (addr (TicketTree.target a p live).val.1) s h z u k scope) :
    Indexed z addr k d (a.erase p big live).ret.book := by
  refine ⟨ok.index.move (fun i hi => step.untouched.outside _ (fun m => ok.separate _ m hi)),
    ok.unique,ok.matches_,?_,ok.names.erase p big live step.order step.values⟩
  intro i hit
  rw [step.order] at hit
  exact ok.separate i (List.mem_of_mem_erase hit)

def Image.extend (v : Image a) (xs : List ℕ) : Image a := { v with all_ := xs }

theorem extend {xs : List ℕ} {regs regs' : Fin K → Word}
    (ok : Indexed v addr h d a.book) (mounted : Mounted H ⟨regs,h⟩ v scope)
    (step : TicketTree.Extends h k d e)
    (pool : TicketTree.Pool k xs (regs' H.arena) scope)
    (same : regs' H.points=regs H.points) (level : regs' H.level=regs H.level)
    (count : regs' H.live=regs H.live)
    (model : TicketTree.At (Arena.project k) e (a.book.intern p).ret)
    (one : TicketTree.Unique e (a.book.intern p).ret)
    (links : TicketTree.Matches e a.data.owners addr) :
    Mounted H ⟨regs',k⟩ (v.extend xs) scope ∧ Indexed (v.extend xs) addr k e (a.book.intern p).ret := by
  have keep (i) (hi : i∈v.live) :=
    step.kept i (mounted.roster.rows.allocated hi) (ok.separate i hi)
  refine ⟨⟨?_,?_,⟨?_,mounted.roster.chain,mounted.roster.nodup⟩,
    pool.chain,pool.nodup,pool.keys,same.trans mounted.first,pool.head⟩,
    model,one,links,fun i hi => (keep i hi).2,⟨ok.names.below,ok.names.read⟩⟩
  · change Header.Level (regs' H.level) _;rw [level];exact mounted.level
  · change Header.Count (regs' H.live) _;rw [count];exact mounted.count
  · intro i hi
    obtain ⟨row_,rd,fields⟩ := mounted.roster.rows _ hi
    exact ⟨row_,(keep i hi).1.trans rd,fields⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
