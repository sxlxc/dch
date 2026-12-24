module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactWhole
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact GuardWindowBridge Schedule Fusion
variable {a b : Event} {bank1 bank2 u mid v : State} {p d : ColumnRay.Shot}
  {sl sr : OracleArray.Slice (SiteInput S)} {e f : EdgeEquality S T H}
  {events : List Event} {g' : Heap}

theorem issuedDivider {east : Bool} {q : Exact.Query} (issued : Issued s t east q events a) :
    t.heap.lookup a.query.sep = some (Contact.divider q) := by
  have ne : a.query.sep ≠ a.slot := fun eq =>
    issued.fresh.2 (Finmap.mem_insert.mpr (.inl eq.symm))
  rw [issued.exact,Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_insert]

theorem invertedTickets (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : bank2.heap = flagged l r t.heap)
    (cut : Deleted (stashHead (reload t bank2)) bank1 bank2 u l r p d τ sl sr)
    (first : Logged x sd h τ false e bank1 u mid events a)
    (second : Logged x sd h τ true f bank2 mid v (a::events) b)
    (east : Changes (d.cells false) v.heap g') (west : Changes (p.cells true) g' y.heap)
    (log : Log y.heap (b::a::events)) (inc : Seed.Contains h y.heap)
    (input : Contact.Input x sd h τ S T H loc) :
    ∃ q r, Ticket y.heap a false q ∧ Ticket y.heap b true r ∧
      Contact.Result h false τ (x.lane sd) (x.lane (!sd)) T e bank1 q ∧
      Contact.Result h true τ (x.lane sd) (x.lane (!sd)) T f bank2 r := by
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
  have back (z) (m : z ∈ x.lane (!sd)) : Wing.Backlink y.heap z := by
    obtain ⟨_,lk,_,_,_,ptr⟩ := input.other.cache _ m
    exact ⟨_,inc _ _ lk,ptr⟩
  exact ⟨q,r,⟨log.live _ (by simp),i1.sep,(preserve _ left).trans (inc2 _ _ (issuedDivider i1)),
    back _ one.second.2⟩,⟨log.live _ (by simp),i2.sep,(preserve _ right).trans (issuedDivider i2),
    back _ two.second.1⟩,one,two⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
