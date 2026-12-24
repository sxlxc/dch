module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanFinish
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

open Contact GuardWindowBridge Schedule
variable {g' : Heap} {a b : Event} {bank1 bank2 u mid v : State} {p d : ColumnRay.Shot}
  {sl sr : OracleArray.Slice (SiteInput S)} {e f : EdgeEquality S T H} {events : List Event}

theorem Deleted.outside (cut : Deleted (stashHead (reload t bank2)) bank1 bank2 u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom) :
    ∀ k ∈ p.cells true ++ d.cells false, k ∉ base := by
  have sub := fork.interior layout
  obtain ⟨_,_,_,lt,rt⟩ := cut.both
  obtain ⟨_,_,left⟩ := lt.trimmed
  obtain ⟨_,_,right⟩ := rt.trimmed
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := left.update
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := right.update
  obtain ⟨_,_,_,br,_⟩ := fork
  intro k m bad
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp bad
  exact br.off k m (Finmap.mem_of_lookup_eq_some (sub _ _ lk))

theorem after_install (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : bank2.heap = flagged l r t.heap)
    (cut : Deleted (stashHead (reload t bank2)) bank1 bank2 u l r p d τ sl sr)
    (first : Logged x sd h τ false e bank1 u mid events a)
    (second : Logged x sd h τ true f bank2 mid v (a::events) b)
    (log : Log base events) (east : Changes (d.cells false) v.heap g')
    (west : Changes (p.cells true) g' y.heap) :
    Seed.Contains base y.heap ∧ Log y.heap (b::a::events) := by
  have reserve := (cut.preserve fork layout hp).1
  obtain ⟨ml,mr,_⟩ := cut.marked fork layout hp
  have off := cut.outside fork layout
  obtain ⟨_,_,_,hp1,_,i1⟩ := first
  obtain ⟨_,_,_,hp2,_,i2⟩ := second
  have inc1 : Seed.Contains u.heap mid.heap := hp1 ▸ i1.frame
  have inc2 : Seed.Contains mid.heap v.heap := hp2 ▸ i2.frame
  have keep (k) (away : k ∉ p.cells true ++ d.cells false) :
      y.heap.lookup k = v.heap.lookup k := by
    rw [List.mem_append,not_or] at away
    rw [west.read away.1,east.read away.2]
  have old : Seed.Contains base y.heap := fun k _ lk =>
    (keep k (fun m => off _ m (Finmap.mem_of_lookup_eq_some lk))).trans
      (inc2 _ _ (inc1 _ _ (reserve _ _ lk)))
  refine ⟨old,i2.log.unique,?_,?_,i2.log.links⟩
  · intro ev m
    apply Eq.trans _ (i2.log.live _ m)
    apply keep
    intro bad
    have mem : ev.slot ∈ u.heap := by
      rcases List.mem_append.mp bad with l|r
      · exact ml.mem l
      exact mr.mem r
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mem
      exact i2.fresh.2 (Finmap.mem_insert.mpr (.inr (hp2.symm ▸
        Finmap.mem_of_lookup_eq_some (inc1 _ _ lk))))
    rcases List.mem_cons.mp m with rfl|m
    · exact i1.fresh.2 (Finmap.mem_insert.mpr (.inr (hp1.symm ▸ mem)))
    exact off _ bad (Finmap.mem_of_lookup_eq_some (log.live _ m))
  intro ev m
  obtain ⟨k,ptr,live⟩ := i2.log.dividers _ m
  exact ⟨k,ptr,(west.mem k).mpr ((east.mem k).mpr live)⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
