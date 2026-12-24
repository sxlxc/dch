module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanAfter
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

open Contact OracleArray
variable {a b u v : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)}
  {other : Heap}

theorem Deleted.survivors (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : b.heap = flagged l r t.heap) :
    Seed.Contains (g.erase j.z.addr) u.heap := by
  obtain ⟨⟨o,part,keys⟩,nd,_⟩ := layout
  obtain ⟨_,_,_,br,_,_,_,_,_,hdr,sp⟩ := id fork
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append] at old
  have core := (old.parent hdr sp).1
  have fresh := br.allocation.region core
  have free (k) (m : k ∈ freshRows l r) : k ∉ g.erase j.z.addr := by
    intro bad
    rcases (core.domain _).mp bad with more|inside
    · exact (List.nodup_append.mp fresh.unique).2.2 k m k more rfl
    exact fresh.free k (List.mem_append_left _ m) inside
  have left : Outside (g.erase j.z.addr) l := ⟨free _ (by simp [freshRows,Shot.cells]),
    fun _ m => free _ (by simp [freshRows,Finmap.mem_keys,m])⟩
  have right : Outside (g.erase j.z.addr) r := ⟨free _ (by simp [freshRows,Shot.cells]),
    fun _ m => free _ (by simp [freshRows,Finmap.mem_keys,m])⟩
  obtain ⟨_,_,_,one,two⟩ := cut.both
  apply two.keep right
  apply one.keep left
  change Seed.Contains (g.erase j.z.addr) b.heap
  rw [hp]
  exact fork.flagged_contains (fun _ _ lk => lk)

theorem Deleted.after (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : b.heap = flagged l r t.heap) (inc : Seed.Contains u.heap v.heap)
    (east : Changes (d.cells false) v.heap other) (west : Changes (p.cells true) other y.heap) :
    Seed.Contains (g.erase j.z.addr) y.heap ∧ p.work = .ptr d.site.addr ∧
      d.work = w ∧ p.site.lo = j.z.lo ∧ d.site.hi = j.z.hi := by
  have keep := cut.survivors fork layout hp
  obtain ⟨_,_,_,lt,rt⟩ := cut.both
  obtain ⟨_,_,left⟩ := lt.trimmed
  obtain ⟨_,_,right⟩ := rt.trimmed
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := left.update
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := right.update
  obtain ⟨_,pop,_,br,_⟩ := fork
  have first := br.link
  have tail := br.tail
  rw [field,br.left.site] at first
  rw [field,br.right.site,pop] at tail
  have last : saved (Phase.ready s w) (arg 8) = w := by
    simp (disch := apply Fusion.slots_ne;decide) [Fusion.reg_saved,Phase.ready,Store.put]
  refine ⟨?_,first,tail.trans last,?_⟩
  · intro k row rd
    have m := Finmap.mem_of_lookup_eq_some rd
    exact (west.read (fun bad => br.off _ (List.mem_append_left _ bad) m)).trans
      ((east.read (fun bad => br.off _ (List.mem_append_right _ bad) m)).trans
        (inc _ _ (keep _ _ rd)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
  exact ⟨rfl,rfl⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
