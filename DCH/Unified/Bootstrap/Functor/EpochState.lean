module

public import DCH.Unified.Bootstrap.Functor.Registry
public import DCH.Unified.Bootstrap.Functor.Layout
public import DCH.Unified.Bootstrap.FunctorQuery
import Mathlib.Tactic

/-! Physical epoch images. The dictionary is the left summand of navigation.
The cabinet stores sixteen words. No address in a transient call or scan
arena is retained between calls. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open Primal.Physical Sentinels.Symbolic PrimaryCatalog PrimaryTicket
open PolyNav PolyNavZipper FunctorQuery FunctorEpoch CostShadow Cabinet
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {S : PhysSecondary hp X} {M : PhysMerger}
  {J : PhysJoinDelete M} {j : ℕ}

abbrev Phase (M : PhysMerger) (hp : Parametric.Heap V D) (j : ℕ) :=
  Tagged M.toMergerSpec hp.toVerticalHeap j

structure Image (S : PhysSecondary hp X) (j : ℕ) where
  tickets : Rows 12
  rest : Rows 12
  dir : TicketState
  root : Word
  count : Word
  power : Word
  allHead : Word
  prim : Rows 12
  layout : Layout j
  nav : RunLayout
  slot : ℕ → PolyFleet.Slot S
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  lineHead : Word
  lineOrder : List ℕ

/-- Keep the four release instructions per row above the fixed header
allocation. Subtracting the fixed part makes the initial credit zero. -/
def primaryCredit (baseline bank : ℕ) (prim : Rows 12) :=
  5 * bank + 4 * (prim.keys.card - baseline)

namespace Image
variable (x : Image S j)

def owned := x.tickets ∪ x.rest
def data := x.owned ∪ x.prim
def head := Word.ptr x.layout.header
def last := Arena.front x.layout.buckets.reverse x.head
def runImage : RunImage S := ⟨x.nav, x.owned, x.slot⟩

def bank (k : Fin (8 * 2)) : Word :=
  match k.val with
  | 0 => x.root
  | 1 => x.count
  | 2 => x.power
  | 3 => x.allHead
  | 4 => x.head
  | 5 => .ptr x.layout.anchor
  | 6 => x.last
  | 7 => x.nav.nodes
  | 8 => x.lineHead
  | 9 => x.nav.root
  | 10 => .nil
  | 11 => .scalar j
  | 12 => .scalar ((2 ^ (j + 1) : ℕ) : ℝ)
  | 13 => .scalar (degree j)
  | 14 => .scalar (rankBudget j)
  | _ => .scalar (rankCapacity j)

def navigation (u : Phase M hp j) (ts : Rows 12) :=
  NavRep S x.nav.c x.nav.e x.nav.addr x.nav.lo x.nav.hi x.lo x.hi x.dir.tkAddr x.nav.pg
    u.book.decode u.book.tag ts (ts ∪ x.rest) x.nav.res (Finset.range u.book.next) x.slot
    x.nav.root x.nav.nodes x.lineHead x.nav.order x.lineOrder
    (RecordKeys.Mutable.named u.book.tag u.data.idx)

def balance (J : PhysJoinDelete M) (cp : ℕ) (u : Phase M hp j)
    (v : TaggedPhase M.toMergerSpec (costHeap D) u.book j) :=
  localCredit S cp (primaryCredit (rankCapacity j + 1) (x.layout.bank J) x.prim)
    x.runImage.credit u.data.balance v.balance

end Image

structure Valid (J : PhysJoinDelete M) (cp : ℕ) (u : Phase M hp j) (x : Image S j)
    (amount : ℕ) : Prop where
  separate : x.tickets.Disjoint x.rest
  apart : x.owned.Disjoint x.prim
  book : TicketRep12 x.tickets u.book x.root x.count x.power x.allHead x.dir
  primary : PrimaryRep12 J u.data.frame u.book x.dir.tkAddr x.tickets x.prim x.head x.layout
  shape : RankShape x.layout
  tidy : Tidy x.layout
  order : x.layout.points = u.data.scan.ret
  nav : x.navigation u x.tickets
  scrubbed : x.navigation u x.layout.clean
  cleanClosure : Closed10 (x.layout.clean ∪ x.rest).keys (x.layout.clean ∪ x.rest)
  linked : rootPageLinked (RecordKeys.Root.named u.book.tag u.data.idx.tree.root)
  keys : match RecordKeys.Root.named u.book.tag u.data.idx.tree.root with
    | .empty => True
    | .live k t => treeValidKeys u.book.tag k t
  isolated : PagesIsolated x.nav.addr x.nav.pg x.owned x.nav.res x.slot
    (rootNodes (RecordKeys.Root.named u.book.tag u.data.idx.tree.root))
  extra : ∀ k ref i, x.nav.e k ref i = .nil
  db : BucketMemory.Valid hp.toVerticalHeap u.book.decode u.data.idx.db
  bounds : validBounds u.book.tag (Finset.range u.book.next)
    (RecordKeys.Mutable.named u.book.tag u.data.idx).bounds
  saved : ∀ k, ChartIndex.Within x.data.keys (x.bank k)
  ticket : ∀ i w, x.tickets.lookup i = some w → Upper x.data.keys w
  registry : ∀ k ref, ref ∈ x.nav.c.nodes.live → ∀ w,
    x.owned.lookup (Registry.Native.loc x.nav.c k ref) = some w → Upper x.data.keys w
  closed : Closed10 x.data.keys x.prim
  mirror : ∃ v, Mirror u.data v ∧ amount = x.balance J cp u v
  blanks : PolyFleet.RegistryBlanks x.nav.c x.owned
  six : ∀ i w, x.tickets.lookup i = some w →
    w 6 = .nil ∨ ∃ k ∈ Finset.range u.book.next, x.dir.tkAddr k = i

variable {cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

theorem Valid.navigation_space (ok : Valid J cp u x amount) :
    x.owned.keys.card ≤ navSpace S M.toMergerSpec * (u.data.count + 2 ^ j + 1) := by
  obtain ⟨v, m, _⟩ := ok.mirror
  exact ok.nav.bkt.owned_card_le.trans (nav_space u m ok.primary.large ok.book ok.nav)

theorem Valid.data_closed (ok : Valid J cp u x amount) : Closed10 x.data.keys x.data := by
  exact closed10_union (nav_closed10_of_metadata ok.nav
    (by rw [Image.data, Finmap.keys_union]; exact Finset.subset_union_left)
    ok.ticket ok.registry) ok.closed

structure Packed (J : PhysJoinDelete M) (cp : ℕ) (u : Phase M hp j) (x : Image S j)
    (amount : ℕ) (cab : Rows 12) (w : Word) (xs : List ℕ) : Prop extends Valid J cp u x amount where
  dis : cab.Disjoint x.data
  chain : ChainAt cab w xs x.bank
  footprint : cab.keys = xs.toFinset
  distinct : xs.Nodup

def Body (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp : ℕ) (u : Phase M hp j)
    (amount : ℕ) (body : Rows 12) (root cabinet nodes : Word) :=
  ∃ x : Image S j, ∃ cab xs, Packed J cp u x amount cab cabinet xs ∧
    body = cab ∪ x.data ∧ root = x.nav.root ∧ nodes = x.nav.nodes

def Active (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp : ℕ)
    (u : Phase M hp j) (n amount : ℕ) := BridgeAt (Body J S cp u amount) n

def residentSpace (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  FunctorEpoch.spaceC 2 (2 * J.C + 6) (navSpace S M.toMergerSpec)

variable {h owned : Rows 12} {r a n : ℕ}

theorem Active.space (ok : Active J S cp u n amount h r a owned)
    (cap : 2 ^ j ≤ 2 ^ 256 + n) (fits : u.data.count ≤ n) :
    owned.keys.card ≤ residentSpace J S * (1 + n) := by
  obtain ⟨_, _, row, _, split, _, _, _, x, cab, xs, pack, rfl, _, _⟩ := ok
  rw [Image.data, ← rows_union_assoc] at split
  exact space_at split cap fits
    (by rw [pack.footprint, List.toFinset_card_of_nodup pack.distinct, pack.chain.length])
    pack.primary.linear pack.toValid.navigation_space

theorem Active.closed (ok : Active J S cp u n amount h r a owned) :
    ∀ i w, owned.lookup i = some w →
      ∀ f : Fin 10, (i = a → f ≠ 3 ∧ f ≠ 5) →
        ∀ k, w (Fin.castAdd 2 f) = .ptr k → k ∈ owned.keys ∧ k ≠ a := by
  obtain ⟨_, _, row, fresh, split, _, hist, spare, x, cab, xs, pack, rfl, root, nodes⟩ := ok
  have inc : x.data.keys ⊆ (cab ∪ x.data).keys := by
    rw [Finmap.keys_union]; exact Finset.subset_union_right
  have saved (k) : ChartIndex.Within (cab ∪ x.data).keys (x.bank k) :=
    fun i ptr => inc (pack.saved k i ptr)
  obtain ⟨head, bank⟩ := cabinet_closed pack.chain pack.footprint
    (by rw [Finmap.keys_union]; exact Finset.subset_union_left) saved
  exact closed_ptrs_union split fresh (closed10_union bank
    (fun i w rd f k ptr => inc (pack.toValid.data_closed i w rd f k ptr))) hist spare
    (root.symm ▸ saved 9) head (nodes.symm ▸ saved 7)

end DCH.Unified.Bootstrap.Functor
