module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingFinish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open scoped Classical

/-- The last deleted cache is outside the remaining interval. Its inward
neighbour is the surviving endpoint of the crossing edge. The facing edge supplies the opposite search node.
The source and the opposite node are ordered from west to east. -/
def endpoints (back : Bool) : Step R_tp 10 := .seqList [
  .copy (slot (arg 7)) (port 3), .read (port 3) 6 (port 2), .read (port 2) (if back then 3 else 1) (port 1),
  .read (port 1) 2 (port 9), .read (port 0) (if back then 3 else 2) (port 4),
  .read (port 4) 2 (port 5), .read (port 5) 0 (port 6), .read (port 5) 1 (port 7),
  .const 1 (port 8)]

def fill (back : Bool) : Step R_tp 10 := .seqList [
  .read (if back then port 7 else port 6) 6 (port 2),
  .read (port 1) 5 (slot (Emit.source (if back then 0 else 1))),
  .read (port 2) 5 (slot (Emit.source (if back then 1 else 0))),
  .alloc (slot (Emit.source 2)),
  .write (slot (Emit.source 2)) 0 (port 8),
  .write (slot (Emit.source 2)) (if back then 1 else 2) (port 9),
  .write (slot (Emit.source 2)) (if back then 2 else 1) (port 3),
  .write (slot (Emit.source 2)) 3 (port 6), .write (slot (Emit.source 2)) 4 (port 7)]

def discover (back : Bool) := Step.seq (endpoints back) (fill back)

def divider (c : Contact) (b : Bool) (v : Loc) : TieBookWrapper.Row :=
  ![.scalar 1,.ptr (if b then c.source else v).cache,.ptr (if b then v else c.source).cache,
    .ptr c.a.cache,.ptr c.b.cache,.nil,.nil,.nil,.nil,.nil]

def staged (s : State) (c : Contact) (b : Bool) :=
  ((s.put (slot (Emit.source (if b then 0 else 1))) (.ptr c.source.node)).put
    (slot (Emit.source (if b then 1 else 0))) (.ptr (if b then c.b else c.a).node)).put (slot (Emit.source 2)) (.ptr c.query.sep)

def extend (f : Heap) (c : Contact) (b : Bool) (v : Loc) :=
  f.insert c.query.sep (divider c b v)

structure Discovery (s : State) (f : Heap) (z : SiteData) (b : Bool) (c : Contact) (v : Loc) : Prop where
  fresh : c.query.sep = s.heap.keys.sup Nat.succ
  blank : ∀ i : Fin 10, i.val < 3 → saved s (Emit.source i) = .nil
  target : saved s (arg 7) = .ptr v.cache
  source : ∃ r, f.lookup c.source.addr = some r ∧ r 5 = .ptr c.source.node ∧
    r 2 = .ptr c.source.cache
  neighbor : ∃ r, f.lookup v.addr = some r ∧ r (if b then 3 else 1) = .ptr c.source.addr
  outsideCache : f.lookup v.cache = some (cached v)
  opposite : f.lookup (if b then c.b else c.a).cache = some (cached (if b then c.b else c.a)) ∧
    ∃ r, f.lookup (if b then c.b else c.a).addr = some r ∧ r 5 = .ptr (if b then c.b else c.a).node
  facing : c.old.a = c.a ∧ c.old.b = c.b
  inv : (boundary z b).kind = .inverted
  line : (boundary z b).line = some c.old
  bound : ∃ w, (f.erase z.addr).lookup (boundary z b).addr = some (boundRow (boundary z b) w)
  edge : (f.erase z.addr).lookup c.old.addr = some (lineRow c.old)
  cache : (f.erase z.addr).lookup c.source.cache = some (cached c.source)
  diff : (boundary z b).addr ≠ c.old.addr

variable {s : State} {f : Heap} {z : SiteData} {b : Bool} {c : Contact} {v : Loc}

theorem Discovery.rows (a : Discovery s f z b c v) (fresh : c.query.sep ∉ f)
    (mem : z.addr ∈ f) : RowsAt ((extend f c b v).erase z.addr) (boundary z b) c b := by
  have inc : Seed.Contains (f.erase z.addr) ((extend f c b v).erase z.addr) := by
    intro i r lk
    have ne := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1
    rw [Finmap.lookup_erase_ne ne] at lk ⊢
    exact Divide.include_insert fresh _ _ _ lk
  obtain ⟨w,lk⟩ := a.bound
  refine ⟨a.inv,a.line,⟨w,inc _ _ lk⟩,inc _ _ a.edge,⟨divider c b v,?_,?_⟩,inc _ _ a.cache,a.diff⟩
  · rw [Finmap.lookup_erase_ne (show c.query.sep ≠ z.addr from fun e => fresh (e.symm ▸ mem))]
    exact Finmap.lookup_insert _
  cases b <;> exact ⟨rfl,rfl,rfl⟩

def loaded (s : State) (c : Contact) (b : Bool) (v : Loc) : State :=
  let k := s.put (port 2) (.ptr (if b then c.b else c.a).addr)
  ⟨(staged k c b).reg,extend s.heap c b v⟩

theorem fill_exec (a : Discovery s f z b c v) (sub : Seed.Contains f s.heap)
    {n : State} (hp : n.heap = s.heap)
    (p : n.reg (port 1) = .ptr c.source.addr) (q : n.reg (port 3) = .ptr v.cache)
    (l : n.reg (port 6) = .ptr c.a.cache) (r : n.reg (port 7) = .ptr c.b.cache)
    (o : n.reg (port 8) = .scalar 1) (cache : n.reg (port 9) = .ptr c.source.cache) :
    (fill b).exec n = some (loaded n c b v) := by
  obtain ⟨_,src,node,_⟩ := a.source
  obtain ⟨opp,other,readO,node'⟩ := a.opposite
  cases b
  · change f.lookup c.a.cache = some (cached c.a) at opp
    change f.lookup c.a.addr = some other at readO
    change other 5 = .ptr c.a.node at node'
    simp +decide [fill,Step.seqList,Step.exec,Store.put,sub _ _ src,sub _ _ opp,sub _ _ readO,
      node,node',cache,← a.fresh,loaded,staged,extend,divider,cached,cacheRow,hp,p,q,l,r,o]
    congr 3;funext i;fin_cases i <;> rfl
  change f.lookup c.b.cache = some (cached c.b) at opp
  change f.lookup c.b.addr = some other at readO
  change other 5 = .ptr c.b.node at node'
  simp +decide [fill,Step.seqList,Step.exec,Store.put,sub _ _ src,sub _ _ opp,sub _ _ readO,
    node,node',cache,← a.fresh,loaded,staged,extend,divider,cached,cacheRow,hp,p,q,l,r,o]
  congr 3;funext i;fin_cases i <;> rfl

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
