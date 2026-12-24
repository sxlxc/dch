module
public import DCH.Unified.Merger.DisjointCoreBack.Connect
public import DCH.Unified.Merger.DisjointCoreBack.Protected

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Mem bit)
open GuardWindowBridge.Schedule

/-- The canonical, left-to-right endpoints of the two divider edges. -/
structure Edges where
  a : Loc
  b : Loc
  c : Loc
  d : Loc
  east : Bool

def Edges.source (q : Edges) := if q.east then q.c else q.a
def Edges.target (q : Edges) := if q.east then q.b else q.d
def Edges.divider (q : Edges) : Row :=
  ![.scalar 1,.ptr q.a.cache,.ptr q.b.cache,.ptr q.c.cache,.ptr q.d.cache,
    .nil,.nil,.nil,.nil,.nil]

def wiredRow (r : Row) (site : ℕ) (tail : Word) : Row :=
  Function.update (Function.update r 5 (.ptr site)) 6 tail

theorem wiredRow_keep (r : Row) (site : ℕ) (tail : Word) (i : Fin 10)
    (keep : i ≠ 5 ∧ i ≠ 6) : wiredRow r site tail i = r i := by
  simp [wiredRow,keep.1,keep.2]

/-- The queue heap uses the same insertion order as the emitting stage. -/
def eventHeap : List Event → Heap
  | [] => ∅
  | e::es => (eventHeap es).insert e.slot e.row

theorem eventHeap_keys (es : List Event) :
    (eventHeap es).keys = (es.map Event.slot).toFinset := by
  induction es <;> simp_all [eventHeap,keys_insert_eq]

def Edges.site (q : Edges) (i : ℕ) : SiteData :=
  let ab : Line := ⟨i,q.a,q.b,none,none,none⟩
  let cd : Line := ⟨i+1,q.c,q.d,none,none,none⟩
  { addr := i+4
    lo := ⟨i+2,.equality,q.source,some (if q.east then ab else cd)⟩
    hi := ⟨i+3,.equality,q.target,some (if q.east then cd else ab)⟩
    handle := .nil
    inner := []
    keys := []
    splitterPhi := 0
    storage := ∅
    owner := none
    polarity := q.source.side
    closed := true
    leftUsed := false
    rightUsed := false }

def Edges.rows (q : Edges) (i : ℕ) (before after_ : Word) : List (ℕ × Row) :=
  [(i,lineRow ⟨i,q.a,q.b,none,none,none⟩),
    (i+1,lineRow ⟨i+1,q.c,q.d,none,none,none⟩),
    (i+2,boundRow (q.site i).lo),(i+3,boundRow (q.site i).hi),
    (i+4,siteRow (q.site i) before after_)]

def insertRows : Heap → List (ℕ × Row) → Heap :=
  List.foldl fun h p => h.insert p.1 p.2

theorem Edges.site_flags (q : Edges) (i : ℕ) :
    (q.site i).flags = .scalar (if q.source.side then 3 else 2) := by
  cases h : q.source.side <;> norm_num [Edges.site,SiteData.flags,h]

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
