module

public import DCH.Unified.Merger.MergerReplace.Query
public import DCH.Merger.Potential
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

abbrev State := Store 48 10
abbrev Code := Routine 48 10
abbrev Micro := Step 48 10
abbrev Row := Fin 10 → Word

inductive Kind where
  | equality | lost | selected | established | inverted
  deriving DecidableEq

def Kind.role : Kind → DCH.Merger.BoundaryRole
  | .equality => .equality
  | .established => .rayExit
  | _ => .verticalAlignment

def Kind.tag : Kind → Word
  | .equality => .nil
  | .lost => .scalar 1
  | .selected => .scalar 2
  | .established => .scalar 3
  | .inverted => .scalar 4

structure Boundary where
  kind : Kind
  vertex : Word
  ray : Word

def Boundary.Stored (h : Rows 10) (w : Word) (b : Boundary) :=
  ∃ i r, w = .ptr i ∧ h.lookup i = some r ∧ r 0 = b.kind.tag ∧
    r 1 = b.vertex ∧ r 2 = b.ray

/-- The bounds and outer cursors borrow rows in the geometric frame.
The root and the two fingers refer to the site's own tree. -/
structure SiteRow where
  nextSite : Word
  leftBound : Word
  rightBound : Word
  outerHead : Word
  outerTail : Word
  polarity : Bool
  closed : Bool
  splitterHandle : Word
  first : Word
  last : Word

def SiteRow.row (x : SiteRow) : Row :=
  ![x.nextSite, x.leftBound, x.rightBound, x.outerHead, x.outerTail,
    Splitter.bitWord x.polarity, Splitter.bitWord x.closed, x.splitterHandle, x.first, x.last]

/-- Only proof indices refer to sequences or their sizes. -/
structure Site where
  cell : SiteRow
  inner : Entries
  phi : ℕ
  /-- Ghost flags for the copies of a pivot retained in both subtrees. -/
  leftUsed : Bool := false
  rightUsed : Bool := false

def Site.Owns (x : Site) (h : Rows 10) : Prop :=
  if x.cell.closed then
    ∃ c, physSplitter.closed x.cell.splitterHandle x.inner c x.phi h
  else
    ∃ p, Rep x.cell.splitterHandle x.cell.first x.cell.last x.inner p h ∧
      x.phi = physSplitter.scale * p

inductive WorklistRep (frame : Rows 10) : Word → List Site → Rows 10 → Prop
  | nil : WorklistRep frame .nil [] frame
  | cons {i x xs tree rest}
      (one : Site.Owns x tree) (tail : WorklistRep frame x.cell.nextSite xs rest)
      (sep : tree.Disjoint rest) (fresh : i ∉ tree ∪ rest) :
      WorklistRep frame (.ptr i) (x::xs) ((tree ∪ rest).insert i x.cell.row)

def units (eligible outer : ℕ) (l r : Kind) (closed : Bool) :=
  5 * eligible + DCH.Merger.sitePotential outer l.role r.role closed

def sitePotential (eligible outer : ℕ) (l r : Kind) (x : Site) :=
  units eligible outer l r x.cell.closed + (1 + (2 * (Color.clock + 3) + 1)) * x.phi

theorem subdivision {a b n m i j : ℕ} (eligible : a+b+1 ≤ n) (partition : i+j ≤ m)
    (l r : Kind) (closed : Bool) (pivot : Kind) :
    units a i l pivot false + units b j pivot r false + 1 ≤ units n m l r closed := by
  have h := DCH.Merger.split_site_credit (le_refl 5) partition l.role r.role
  cases pivot <;> simp [units, Kind.role, DCH.Merger.sitePotential,
    DCH.Merger.Phase.credit, DCH.Merger.BoundaryRole.credit] at h ⊢ <;> omega

theorem establish (n i j : ℕ) (r : Kind) (b : Bool) :
    units n i .established r b + j + 1 = units n (i+j) .selected r b := by
  simp [units, Kind.role, DCH.Merger.sitePotential, DCH.Merger.BoundaryRole.credit]
  omega

end DCH.Unified.Merger.SiteWorklist
