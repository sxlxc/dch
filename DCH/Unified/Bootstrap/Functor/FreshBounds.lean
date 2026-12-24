module

public import DCH.Unified.Bootstrap.Functor.IssuedNav
import Mathlib.Tactic

/-! A journal only writes nonzero bounds at tickets of its report arcs.
A newly interned point therefore needs no initialization of old bounds. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open IntervalTree Sentinels.Symbolic
variable {b : TicketBook} {i : ℕ}

def Untouched (i : ℕ) (s : Sentinels.Symbolic.Mutable V) := s.bounds i = (.zero, .zero)

theorem fresh_chunk (hp : VerticalHeap V D) (old : b.next ≤ i) (s : Sentinels.Symbolic.Mutable V)
    (hz : Untouched i s) (r : Sentinels.Symbolic.Report) (src : Support.report b.domain r) :
    Untouched i (writeChunk hp b.decode (powers b.tag) b.tag s r).ret.data := by
  unfold writeChunk
  dsimp only
  split
  · exact hz
  · rename_i u _
    exact (Support.walk_eq (V := Untouched i) (P := fun e : Edit => e.1 < b.next)
      (F := fun z (e : Edit) => write hp b.decode (powers b.tag) z e.1 e.2)
      (G := fun z (e : Edit) => write hp b.decode (powers b.tag) z e.1 e.2)
      (fun z kept e inside => ⟨rfl, by
        simp only [Untouched, write, ite_eq_right (show i ≠ e.1 by omega)]
        exact kept⟩)
      s hz (blockEdits b.tag r u) (by
        intro e mem
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
        exact (b.named (src.2.2 a ha).1).1)).2

theorem fresh_call (hp : VerticalHeap V D) (old : b.next ≤ i) (s : Sentinels.Symbolic.Mutable V)
    (hz : Untouched i s) (c : SCall) (src : Support.all (Support.report b.domain) c.reports) :
    Untouched i (c.exec hp b.decode (powers b.tag) b.tag j s).ret.data := by
  cases c with
  | erase => exact hz
  | publish gone born =>
    let f := insertKey hp b.decode (powers b.tag) (degree j)
    let g := fun z (e : Edit) => write hp b.decode (powers b.tag) z e.1 e.2
    let w := writeChunk hp b.decode (powers b.tag) b.tag
    have first := (Support.walk_eq (F := f) (G := f) (V := Untouched i) (P := fun _ => True)
      (fun _ h _ _ => ⟨rfl, h⟩) s hz (endpoints born) (fun _ _ => trivial)).2
    have second := (Support.walk_eq (F := g) (G := g) (V := Untouched i) (P := fun e => e.2 = none)
      (fun z h e zero => ⟨rfl, by
        simp only [Untouched, g, write, zero, Option.elim_none]
        split <;> first | rfl | exact h⟩) _ first (retired gone) (by
          intro e mem
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
          rfl)).2
    exact (Support.walk_eq (F := w) (G := w) (V := Untouched i) (P := Support.report b.domain)
      (fun z h r rr => ⟨rfl, fresh_chunk hp old z h r rr⟩) _ second born src).2

theorem fresh_run (hp : VerticalHeap V D) (old : b.next ≤ i) (s : Sentinels.Symbolic.Mutable V)
    (hz : Untouched i s) (cs : List SCall)
    (src : ∀ c ∈ cs, Support.all (Support.report b.domain) c.reports) :
    Untouched i (ExecSymbolic hp b.decode b.tag j s cs).ret.data := by
  induction cs generalizing s with
  | nil => exact hz
  | cons c cs ih =>
    exact ih _ (fresh_call hp old s hz c (src c List.mem_cons_self))
      (fun a ha => src a (List.mem_cons_of_mem _ ha))

theorem new_line_zero (u : Phase M hp j) {b' : TicketBook} (ext : u.book.Extends b') :
    (RecordKeys.Mutable.named b'.tag u.data.idx).bounds u.book.next = (.zero, .zero) := by
  obtain ⟨_, _, _, _, _, _, _, tr, scope⟩ := u.data.history
  have zero : Untouched u.book.next u.data.idx := by
    rw [← tr.index]
    exact fresh_run (b := u.book) hp.toVerticalHeap le_rfl (Sentinels.Symbolic.empty hp.toVerticalHeap) rfl _ (fun c h => Support.source_scope (tr.source c h) scope)
  rw [named_extension u ext]
  simp only [Untouched] at zero
  simp only [RecordKeys.Mutable.named, RecordKeys.names, zero, RecordKeys.Key.named]

end DCH.Unified.Bootstrap.Functor
