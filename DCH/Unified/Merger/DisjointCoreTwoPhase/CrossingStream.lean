module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventHeap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open scoped Classical

variable {s t : State} {f phy : Heap} {z : SiteData} {b : Bool} {c : Contact} {v : Loc}
    {pool : Finset Point} {es : Entries} {xs : List Event}

theorem divider_meet (off : c.query.sep ∉ phy)
    (cache : ∀ a ∈ [c.source,v,c.a,c.b], Shadow.Cache phy a) :
    let l := if b then c.source else v
    let r := if b then v else c.source
    SymbolicBridgeSearch.SymSepRow (extend phy c b v) c.query.sep
      (.meet l.point r.point c.a.point c.b.point l.cache r.cache c.a.cache c.b.cache) := by
  intro l r
  have live (a) (m : a ∈ [c.source,v,c.a,c.b]) :
      SymbolicBridgeSearch.TaggedPointRow (extend phy c b v) a.cache a.point :=
    ⟨_,Divide.include_insert off _ _ _ (cache a m),rfl,rfl,rfl⟩
  exact ⟨divider c b v,Finmap.lookup_insert _,rfl,rfl,rfl,rfl,rfl,
    live l (by cases b <;> simp [l]),live r (by cases b <;> simp [r]),
    live _ (by simp),live _ (by simp)⟩

private theorem extend_stream (seq : DisjointCoreBack.LocalSearch.Stream f phy pool es xs)
    (off : c.query.sep ∉ f) (free : c.query.sep ∉ phy) :
    DisjointCoreBack.LocalSearch.Stream (extend f c b v) (extend phy c b v) pool es xs := by
  have sub : Seed.Contains f (extend f c b v) := Divide.include_insert off _
  induction xs with
  | nil => trivial
  | cons e xs ih =>
    obtain ⟨lk,link,valid,⟨clip⟩,apart,tail⟩ := seq
    have ne : e.slot ≠ c.query.sep := fun eq => off (eq ▸ Finmap.mem_of_lookup_eq_some lk)
    have inc : Seed.Contains phy (extend phy c b v) := Divide.include_insert free _
    exact ⟨sub _ _ lk,link,valid,
      ⟨clip.z,clip.z.move clip.live inc,clip.left,clip.right,clip.chains.extend (clip.z.sub inc)⟩,
      fun m => apart ((Finmap.mem_insert.mp m).resolve_left ne),ih tail⟩

/-- Lift the original queue through the divider allocation. Only the new
ticket requires a search and clipping proof. -/
theorem NewIssue.of_stream (a : Discovery s f z b c v) (sub : Seed.Contains f s.heap)
    (pos : saved s anchor = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (head : saved s (Emit.source 3) = headE xs)
    (seq : DisjointCoreBack.LocalSearch.Stream f phy pool es xs)
    (nd : (xs.map Event.slot).Nodup) (away : ∀ i ∈ xs.map Event.slot, Outside i z b c)
    (inc : Seed.Contains phy f) (fixed : ∀ i ∈ phy, Outside i z b c)
    (mem : z.addr ∈ f)
    (valid : ∃ base, Valid base pool es (Emit.ticket (staged s c b) c.query))
    (clip : Nonempty (Clipped (extend phy c b v) (Emit.ticket (staged s c b) c.query))) :
    NewIssue s f z b c v (extend phy c b v) pool es xs := by
  have off : c.query.sep ∉ f := by
    obtain fresh : c.query.sep ∉ s.heap := a.fresh.symm ▸ FingerTree24Mut.fresh_notMem_heap _
    intro m
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact fresh (Finmap.mem_of_lookup_eq_some (sub _ _ lk))
  have present {i} (m : i ∈ phy) : i ∈ f := by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact Finmap.mem_of_lookup_eq_some (inc _ _ lk)
  refine ⟨⟨?_,?_,?_,?_,extend_stream seq off (fun m => off (present m)),nd,away,?_,?_,valid,clip⟩,
    fun e m => present (Emit.stream_keys seq e m).2.1⟩
  · cases b <;> simp +decide [staged,saved,Store.extra,Store.put,slot] <;> exact pos
  · exact Function.update_self ..
  · cases b <;> simp +decide [staged,saved,Store.extra,Store.put,slot] <;> exact zero
  · cases b <;> simp +decide [staged,saved,Store.extra,Store.put,slot] <;> exact head
  · intro i row lk
    by_cases eq : i = c.query.sep
    · subst i;simp [extend] at lk ⊢;exact lk
    rw [extend,Finmap.lookup_insert_of_ne _ eq] at lk ⊢
    exact inc _ _ lk
  intro i m
  rcases Finmap.mem_insert.mp m with rfl|m
  · exact a.outside off mem
  exact fixed _ m

/-- The new separator is in the search frame, disjoint from the entire
event tape. Its row remains readable after the event tape is detached. -/
theorem Emitted.split (out : Emitted t c b v phy pool es xs) :
    ∃ (e : Event) (g : Heap), e.query = c.query ∧ saved t (Emit.source 3) = .ptr e.slot ∧
      Split t.heap (Emit.eventHeap (e::xs)) g ∧ g.lookup c.query.sep = some (divider c b v) ∧
      c.query.sep ∈ phy ∧ t.size = 1 + xs.length + g.keys.card := by
  obtain ⟨e,query,_,_,_,top,seq,nd⟩ := out.event
  have present : c.query.sep ∈ phy := query ▸ (Emit.stream_keys seq e List.mem_cons_self).2.1
  have off : c.query.sep ∉ Emit.eventHeap (e::xs) := by
    rw [← Finmap.mem_keys,Emit.event_keys,List.mem_toFinset]
    intro m
    obtain ⟨a,ma,eq⟩ := List.mem_map.mp m
    exact (Emit.stream_keys seq _ ma).2.2 (eq.symm ▸ present)
  obtain ⟨g,sp⟩ := Emit.stream_split seq
  refine ⟨e,g,query,top,sp,?_,present,?_⟩
  · have row := out.row
    rwa [sp.eq,Finmap.lookup_union_right off] at row
  change t.heap.keys.card = _
  rw [sp.size,Emit.event_size nd,List.length_cons,Nat.add_comm xs.length 1]

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
