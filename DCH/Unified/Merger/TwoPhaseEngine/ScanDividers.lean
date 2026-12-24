module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanFraming
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open Contact GuardWindowBridge Schedule
variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {l r : ColumnRay.Shot} {js : List (Job S T H)} {done : List SiteData}
  {a b : Event} {bank1 bank2 u mid v : State} {p d : ColumnRay.Shot}
  {sl sr : OracleArray.Slice (SiteInput S)} {e f : EdgeEquality S T H}
  {events : List Event} {g' : Heap}

/-- The four cache reads come from the exterior. The newly allocated
row is pinned separately so it can be projected out of the scan frame. -/
def DividerAt (h g : Heap) (a : Event) :=
  ∃ q : Exact.Query, q.ready h ∧ a.query.z = separator q ∧
    a.row 2 = .ptr a.query.sep ∧ g.lookup a.query.sep = some (Contact.divider q)

theorem DividerAt.move (live : DividerAt h g a)
    (eq : base.lookup a.query.sep = g.lookup a.query.sep) : DividerAt h base a := by
  obtain ⟨q,ready,sym,ptr,lk⟩ := live
  exact ⟨_,ready,sym,ptr,eq.trans lk⟩

theorem DividerAt.mono (live : DividerAt h g a) (inc : Seed.Contains g base) :
    DividerAt h base a := by
  obtain ⟨q,ready,sym,ptr,lk⟩ := live
  exact ⟨_,ready,sym,ptr,inc _ _ lk⟩

theorem DividerAt.valid (live : DividerAt h g a) (inc : Seed.Contains h g) :
    a.row 2 = .ptr a.query.sep ∧ SymbolicBridgeSearch.SymSepRow g a.query.sep a.query.z := by
  obtain ⟨q,ready,sym,ptr,lk⟩ := live
  exact ⟨ptr,by rw [sym];exact separator_row ready inc lk⟩

theorem Deleted.dividers (cut : Deleted (stashHead (reload t bank2)) bank1 bank2 u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : bank2.heap = flagged l r t.heap)
    (first : Logged x sd h τ false e bank1 u mid events a)
    (second : Logged x sd h τ true f bank2 mid v (a::events) b)
    (east : Changes (d.cells false) v.heap g') (west : Changes (p.cells true) g' y.heap) :
    ∀ item ∈ [b,a], DividerAt h y.heap item := by
  obtain ⟨ml,mr,_⟩ := cut.marked fork layout hp
  obtain ⟨q,_,one,hp1,_,i1⟩ := first
  obtain ⟨r,_,two,hp2,_,i2⟩ := second
  have inc1 : Seed.Contains u.heap mid.heap := hp1 ▸ i1.frame
  have inc2 : Seed.Contains mid.heap v.heap := hp2 ▸ i2.frame
  have preserve (k) (fresh : k ∉ u.heap) : y.heap.lookup k = v.heap.lookup k := by
    rw [west.read (fun m => fresh (ml.mem m)),east.read (fun m => fresh (mr.mem m))]
  have left : a.query.sep ∉ u.heap := hp1 ▸ i1.fresh.1
  have right : b.query.sep ∉ u.heap := by
    intro m
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact i2.fresh.1 (hp2.symm ▸ Finmap.mem_of_lookup_eq_some (inc1 _ _ lk))
  intro item m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,two.ready,i2.symbolic,i2.sep,(preserve _ right).trans (issuedDivider i2)⟩
  rw [List.mem_singleton.mp m]
  exact ⟨_,one.ready,i1.symbolic,i1.sep,(preserve _ left).trans (inc2 _ _ (issuedDivider i1))⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
