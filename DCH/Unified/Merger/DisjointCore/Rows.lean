module
public import DCH.Unified.Merger.DisjointCore.Components
public import DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open PerturbCmp
open TieBookWrapper (bit)

def front (xs : List ℕ) := optPtr xs.head?
def prev (xs : List ℕ) (i : ℕ) := optPtr ((xs.take i).getLast?)
def next (xs : List ℕ) (i : ℕ) := optPtr xs[i+1]?

structure Loc where
  addr : ℕ
  base : Option ℕ
  cache : ℕ
  node : ℕ
  side : Bool
  point : TaggedPoint
  incident : Option ℕ
  shortcut : Option ℕ

/-- Field 2 is the code consumed by the symbolic predicates. The remaining
three scalar fields also expose the side, demotion bit and guard index. -/
def cacheRow (v : Loc) : Row :=
  let pad := match v.point.tag with
    | .boundary b => 1 + (boundaryIdx b).val
    | _ => 0
  ![.scalar v.point.pt.1,.scalar v.point.pt.2,.scalar v.point.tag.code,
    bit v.side,bit (v.point.tag == .demoted),.scalar pad,.ptr v.addr,.nil,.nil,.nil]

def locRow (v : Loc) (before after_ hp hn : Word) : Row :=
  ![optPtr v.base,after_,.ptr v.cache,before,bit v.side,.ptr v.node,
    optPtr v.incident,optPtr v.shortcut,hp,hn]

structure Line where
  addr : ℕ
  a : Loc
  b : Loc
  hitA : Option Loc
  hitB : Option Loc
  route : Option ℕ
def lineRow (l : Line) : Row :=
  ![.ptr l.a.cache,.ptr l.b.cache,optPtr (l.hitA.map Loc.cache),optPtr (l.hitB.map Loc.cache),
    optPtr l.route,.nil,.nil,.nil,.nil,.nil]

inductive Kind where
  | equality | awaiting | established | inverted
  deriving DecidableEq

def Kind.code : Kind → ℝ
  | .equality => 0
  | .awaiting => 1
  | .established => 2
  | .inverted => 3

structure BoundRec where
  addr : ℕ
  kind : Kind
  vertex : Loc
  line : Option Line

def boundRow (b : BoundRec) (stop : Word := .nil) : Row :=
  ![.scalar b.kind.code,.ptr b.vertex.cache,optPtr (b.line.map Line.addr),stop,
    .ptr b.vertex.addr,.nil,.nil,.nil,.nil,.nil]

structure OwnerRec where
  addr : ℕ
  left : Loc
  right : Loc
  leftSrc : Loc
  rightSrc : Loc

def ownerRow (o : OwnerRec) (site : ℕ) (loss : Bool := false) : Row :=
  ![.ptr o.left.node,.ptr o.right.node,.ptr o.leftSrc.node,.ptr o.rightSrc.node,
    bit loss,.ptr site,.nil,.nil,.nil,.nil]

structure SiteData where
  addr : ℕ
  lo : BoundRec
  hi : BoundRec
  handle : Word
  inner : List Loc
  keys : List ℝ
  splitterPhi : ℕ
  storage : Heap
  owner : Option OwnerRec
  polarity : Bool
  closed : Bool
  leftUsed : Bool
  rightUsed : Bool

def SiteData.flags (s : SiteData) : Word :=
  .scalar (s.polarity.toNat + 2*s.closed.toNat + 4*s.leftUsed.toNat + 8*s.rightUsed.toNat : ℕ)

def siteRow (s : SiteData) (before after_ : Word)
    (outerHead outerTail work : Word := .nil) : Row :=
  ![before,after_,.ptr s.lo.addr,.ptr s.hi.addr,s.handle,optPtr (s.owner.map OwnerRec.addr),
    s.flags,outerHead,outerTail,work]

def rayVertex (before after_ : Word) (cache : ℕ) : Row :=
  ![before,after_,.ptr cache,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

abbrev HitSites := Fin 4 → Option ℕ

def noHits : HitSites := fun _ => none

structure Cut where
  addr : ℕ
  left : Loc
  right : Loc
  hitSites : HitSites

def cutPointRow (p : TaggedPoint) : Row :=
  ![.scalar p.pt.1,.scalar p.pt.2,.scalar p.tag.code,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def Cut.ids (c : Cut) := [c.addr,c.left.cache,c.right.cache]

def cutRow (c : Cut) (before tail : Word) : Row :=
  ![.ptr c.left.cache,.ptr c.right.cache,tail,optPtr (c.hitSites 0),optPtr (c.hitSites 1),
    optPtr (c.hitSites 2),optPtr (c.hitSites 3),before,.nil,.nil]

def Cut.symbolic (c : Cut) : SymbolicCreate.SymShortcut := ⟨c.left.point,c.right.point⟩

structure Data where
  lane : Bool → List Loc
  archive : Bool → List SiteData
  cuts : Bool → List Cut
  hull : List Loc
  jump : Bool → PointerBridgeSearch.Links
  /-- Geometric order of the records. Creation initially uses the physical
  archive order. A local edit can prepend the new block in storage while
  inserting its ordinary cells into the middle of the search spine. -/
  presentation : Option (Bool → List SiteData) := none

/-- The optional ordering describes the very same records, including
all auxiliary rows and suspended searches. -/
def Data.serial (x : Data) (d : Bool) : List SiteData :=
  match x.presentation with
  | none => x.archive d
  | some f => if (f d).Perm (x.archive d) then f d else x.archive d

theorem Data.serial_perm (x : Data) (d : Bool) : (x.serial d).Perm (x.archive d) := by
  unfold serial
  split
  · exact List.Perm.refl _
  split
  · assumption
  exact List.Perm.refl _

@[simp] theorem Data.mem_serial {x : Data} {d : Bool} {z : SiteData} :
    z ∈ x.serial d ↔ z ∈ x.archive d := (x.serial_perm d).mem_iff

theorem Data.serial_initial {x : Data} (e : x.presentation = none) (d : Bool) :
    x.serial d = x.archive d := by rw [serial,e]

def Data.all (x : Data) := x.lane false ++ x.lane true
def Data.both (x : Data) := x.archive false ++ x.archive true

def headerRow (x : Data) : Row :=
  ![front ((x.lane false).map Loc.addr),front ((x.lane true).map Loc.addr),
    front ((x.lane false).map Loc.node),front ((x.lane true).map Loc.node),
    front ((x.archive false).map SiteData.addr),front ((x.archive true).map SiteData.addr),
    front ((x.cuts false).map Cut.addr),front ((x.cuts true).map Cut.addr),
    front (x.hull.map Loc.addr),.nil]

end DCH.Unified.Merger.DisjointCore
