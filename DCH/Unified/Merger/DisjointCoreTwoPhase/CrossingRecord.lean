module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingLoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open GuardWindowBridge Schedule
open scoped Classical

/-- Previous dividers belong to the frame before the current allocation. -/
structure NewIssue (s : State) (f : Heap) (z : SiteData) (b : Bool) (c : Contact) (v : Loc)
    (phy : Heap) (pool : Finset Point) (es : Entries) (xs : List Event) : Prop extends
    Issue (staged s c b) (extend f c b v) z b c phy pool es xs where
  previous : ∀ e ∈ xs, e.query.sep ∈ f

structure Emitted (t : State) (c : Contact) (b : Bool) (v : Loc)
    (phy : Heap) (pool : Finset Point) (es : Entries) (xs : List Event) : Prop where
  clear : saved t (Emit.source 2) = .nil
  row : t.heap.lookup c.query.sep = some (divider c b v)
  oppositeCache : t.heap.lookup (if b then c.b else c.a).cache = some (cached (if b then c.b else c.a))
  event : ∃ e : Event, e.query = c.query ∧
    e.row 0 = .ptr (if b then c.source else c.a).node ∧
    e.row 1 = .ptr (if b then c.b else c.source).node ∧ e.row 2 = .ptr c.query.sep ∧
    saved t (Emit.source 3) = .ptr e.slot ∧
    DisjointCoreBack.LocalSearch.Stream t.heap phy pool es (e::xs) ∧
    ((e::xs).map Event.slot).Nodup

variable {s t : State} {f phy : Heap} {z : SiteData} {b : Bool} {c : Contact} {v : Loc}
    {pool : Finset Point} {es : Entries} {xs : List Event}

theorem NewIssue.prepend (ni : NewIssue s f z b c v phy pool es xs)
    (off : c.query.sep ∉ f) (bank : saved t = saved (staged s c b)) :
    let e := Emit.ticket t c.query
    e.row 0 = .ptr (if b then c.source else c.a).node ∧
    e.row 1 = .ptr (if b then c.b else c.source).node ∧ e.row 2 = .ptr c.query.sep ∧
    Emit.cons e xs = e::xs := by
  intro e
  have key : e.row 2 = .ptr c.query.sep := (congrFun bank _).trans ni.divider
  refine ⟨?_,?_,key,?_⟩
  · change saved t (Emit.source 0) = _
    rw [bank]
    cases b <;> simp +decide [staged,saved,Store.extra,Store.put,slot]
  · change saved t (Emit.source 1) = _
    rw [bank]
    cases b <;> simp +decide [staged,saved,Store.extra,Store.put,slot]
  cases xs with
  | nil => rfl
  | cons a xs =>
    obtain ⟨_,val⟩ := ni.stream.2.2.1
    have ne : e.row 2 ≠ a.row 2 := by
      rw [key,val.divider]
      exact fun eq => off ((Word.ptr.inj eq).symm ▸ ni.previous a List.mem_cons_self)
    rw [Emit.cons,ite_eq_right ne]

theorem Discovery.outside (a : Discovery s f z b c v) (off : c.query.sep ∉ f)
    (mem : z.addr ∈ f) : Outside c.query.sep z b c := by
  have ne {i r} (lk : (f.erase z.addr).lookup i = some r) : c.query.sep ≠ i :=
    fun eq => off (eq.symm ▸ (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).2)
  exact ⟨fun eq => off (eq.symm ▸ mem),ne a.bound.choose_spec,ne a.edge⟩

theorem Discovery.cache_outside {p q l r} (a : Discovery s f z b c v)
    (head : f.lookup z.addr = some (siteRow z p q l r)) :
    Outside (if b then c.b else c.a).cache z b c := by
  have read := a.opposite.1
  have diff {i row} (lk : f.lookup i = some row) (ne : row 6 ≠ .ptr (if b then c.b else c.a).addr) :
      (if b then c.b else c.a).cache ≠ i := by
    intro eq
    rw [eq] at read
    exact ne (congrFun (Option.some.inj (lk.symm.trans read)) 6)
  obtain ⟨_,bound⟩ := a.bound
  have edge := a.edge
  rw [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some bound)).1] at bound
  rw [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some edge)).1] at edge
  exact ⟨diff head (by change Word.scalar _ ≠ _;simp),diff bound (by change Word.nil ≠ _;simp),
    diff edge (by change Word.nil ≠ _;simp)⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
