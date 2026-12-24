module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseProtected
public import DCH.Merger.MarkerScheduleSite
import Mathlib.Tactic

/-! The marker intervals visited by the post-edit spine pass. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


open Overlay

/-- One pair of neighboring markers in the geometric order of ordinary sites.
When the pair belongs to the same selected point, its two descriptors are in
adjacent site records. -/
structure Job where
  west : BoundRec
  east : BoundRec
  own : Bool
  lane : Bool
  earlier : ℕ
  later : ℕ

def inside (z : SiteData) : Job := ⟨z.lo,z.hi,false,!z.polarity,z.addr,z.addr⟩

def across (z y : SiteData) : Job := ⟨z.hi,y.lo,true,!z.polarity,z.addr,y.addr⟩

def extra (z : SiteData) : List SiteData → List Job
  | [] => []
  | y::_ => if z.hi.kind = .established then [across z y] else []

def jobs : List SiteData → List Job
  | [] => []
  | z::zs => inside z :: (extra z zs ++ jobs zs)

def Details (τ : Params) (j : Job) (m : MarkerGap S T H) : Prop :=
  (∃ p : SiteEnd S T H, j.west.matches τ j.own p ∧
    m.lo = (if j.own then p.toLeft else p.toRight)) ∧
  (∃ q : SiteEnd S T H, j.east.matches τ (!j.own) q ∧
    m.hi = (if j.own then q.toRight else q.toLeft)) ∧
  ∃ a ∈ T, ∃ b ∈ T, a.1 < m.lo.1 ∧ m.hi.1 < b.1

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
