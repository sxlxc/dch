module
public import DCH.Unified.Merger.SpineCore.Routes
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalWindow
public import DCH.Merger.SearchSpineAnchor
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Set Overlay Historical DisjointCoreWindow

/-- The first padded bridge goes from left to right. Its first ordinary
cell belongs to the left archive. At an equality the two cursors swap. -/
def interleave : ℕ → List SiteData → List SiteData → List SiteData
  | 0, _, _ => []
  | _+1, [], _ => []
  | n+1, z::zs, ys => z :: if z.hi.kind = .equality then interleave n ys zs
      else interleave n zs ys

def spine (x : Data) := interleave x.both.length (History.plain x false) (History.plain x true)

def SitesLinked (x : Data) (h : Heap) :=
  ∀ pre z post, spine x = pre ++ z :: post → ∃ row, h.lookup z.addr = some row ∧
    row 7 = optPtr (pre.getLast?.map SiteData.addr) ∧ row 8 = optPtr (post.head?.map SiteData.addr)

def CutEndpoints (x : Data) (h : Heap) :=
  ∀ d, ∀ c ∈ x.cuts d, ∃ a b, DisjointCore.Bracket (x.lane d) c a b ∧
    ∃ row, h.lookup c.addr = some row ∧ row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache

structure Columns where
  lo : SiteData → ℝ
  hi : SiteData → ℝ

structure Ordered (x : Data) (c : Columns) : Prop where
  width : ∀ z ∈ spine x, c.lo z < c.hi z
  sorted : (spine x).Pairwise (fun z y => c.hi z ≤ c.lo y)
  adjacent : ∀ pre z y post, spine x = pre ++ z :: y :: post → c.hi z = c.lo y

def Reflects (τ : Params) (S V : Finset Point) (H : Finset Shortcut)
    (ss : List SiteData) (c : Columns) :=
  ∀ z ∈ ss, ∀ a b : SiteEnd S V H, z.lo.matches τ false a → z.hi.matches τ true b →
    c.lo z = a.point.1 ∧ c.hi z = b.point.1

def PinnedVertex (τ : Params) (A : Inputs) (x : Data) (d : Bool) (v : Loc) : Prop :=
  v.eval τ ∈ ClippedChain (A.side d).toFinset (x.family τ d) ∨
  ∃ c ∈ x.cuts d, ∃ a, DisjointCoreCreate.Bridge.Consecutive (x.lane d) a v ∧
    a.shortcut ≠ some c.addr ∧ v.shortcut = some c.addr

def Pinned (τ : Params) (A : Inputs) (x : Data) (h : Heap) (c : Columns) (d : Bool) :=
  ∀ P : History.Pair τ (A.side (!d)).toFinset (A.side d).toFinset
      (x.family τ d) (x.family τ (!d)) (History.plain x (!d)) (History.plain x d),
    ∀ v ∈ x.lane d, PinnedVertex τ A x d v →
      (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 →
      (v.eval τ).1 ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d) →
      ∃ e, P.archive.Landing (v.eval τ).1 e ∧ ∃ z ∈ spine x,
        c.lo z = e.point.1 ∧ (v.eval τ).1 < c.hi z ∧
          ∃ row, h.lookup v.cache = some row ∧ row 8 = .ptr z.addr

/-- At the two extremal crossings the missing exterior link is null.
Every interior crossing has the two immediate neighbors. -/
def OwnerLinks (τ : Params) (A : Inputs) (x : Data) (h : Heap) (c : Columns) :=
  ∀ s ∈ x.both, ∀ o ∈ s.owner,
    ∃ e ∈ upperHull A.left.toFinset, e ∈ upperHull A.right.toFinset ∧
      e.1 ∈ Ioo (o.left.eval τ).1 (o.right.eval τ).1 ∧
      ∃ pre post, spine x = pre ++ post ∧
        (∀ z ∈ pre.getLast?, z ∈ History.plain x (!o.left.side) ∧
          z.hi.kind = .equality ∧ c.hi z = e.1) ∧
        (∀ z ∈ post.head?, z ∈ History.plain x o.left.side ∧
          z.lo.kind = .equality ∧ c.lo z = e.1) ∧
        ∃ row, h.lookup o.addr = some row ∧ row 6 = optPtr (pre.getLast?.map SiteData.addr) ∧
          row 7 = optPtr (post.head?.map SiteData.addr)

/-- Only a clear vertex or the first marked vertex of a shortcut can carry a pin. -/
def Enabled (x : Data) (v : Loc) :=
  v.shortcut = none ∨ ∃ a, DisjointCoreCreate.Bridge.Consecutive (x.lane v.side) a v ∧ a.shortcut ≠ v.shortcut

def Assigned (x : Data) (t : Params) (c : Columns) (h : Heap) :=
  ∀ v ∈ x.all, ∀ row, h.lookup v.cache = some row → row 8 = .nil ∨
    Enabled x v ∧ ∃ z ∈ spine x, row 8 = .ptr z.addr ∧ (v.eval t).1 ∈ Set.Ico (c.lo z) (c.hi z) ∧ v.side ≠ z.polarity

structure Geometry (τ : Params) (A : Inputs) (x : Data) (h : Heap) (c : Columns) : Prop where
  order : Ordered x c
  bounds : ∀ d, Reflects τ (A.side (!d)).toFinset (A.side d).toFinset
    (x.family τ d) (History.plain x (!d)) c
  pins : ∀ d, Pinned τ A x h c d
  owners : OwnerLinks τ A x h c
  assigned : Assigned x τ c h

end DCH.Unified.Merger.SpineCore
