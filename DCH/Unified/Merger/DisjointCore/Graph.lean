module
public import DCH.Unified.Merger.DisjointCore.Rows
public import DCH.Unified.Merger.CertRefine.PerturbBridge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open PerturbCmp TaggedBridgeSearch
open MergerReplace.Search (atAddr model)
open CertRefine.PerturbBridge (wrap)

def real (H : Finset Point) (b : Bool) (p : Point) : TaggedPoint :=
  ⟨p,if b then .right else if p ∈ H then .demoted else .left⟩

def source (I : Inputs) (H : Finset Point) (b : Bool) : List TaggedPoint :=
  if b then wrap .hidden (wrap .gate (I.right.map (real H true)))
  else wrap .outer (wrap .inner (I.left.map (real H false)))

def Loc.virtual (v : Loc) : Bool :=
  match v.point.tag with
  | .boundary _ => true
  | _ => false

def Data.hullLinks (x : Data) (v : Loc) (p q : Word) : Prop :=
  let ids := x.hull.map Loc.addr
  if v.addr ∈ ids then p = prev ids (ids.idxOf v.addr) ∧ q = next ids (ids.idxOf v.addr)
  else p = .nil ∧ q = .nil

structure Lane (x : Data) (h : Heap) (b : Bool) : Prop where
  cells : ∀ i (hi : i < (x.lane b).length),
    let v := (x.lane b)[i]
    let ids := (x.lane b).map Loc.addr
    v.side = b ∧ (v.base = none ↔ v.virtual = true) ∧
      h.lookup v.cache = some (cacheRow v) ∧
      ∃ p q, x.hullLinks v p q ∧
        h.lookup v.addr = some (locRow v (prev ids i) (next ids i) p q)
  tagged : PtrChainTagged h (atAddr ((x.lane b).map Loc.node))
    (fun i => .ptr (atAddr ((x.lane b).map Loc.addr) i))
    ⟨model ((x.lane b).map Loc.point),x.jump b⟩
  cut : ∀ i (hi : i < (x.cuts b).length),
    let c := (x.cuts b)[i]
    h.lookup c.left.cache = some (cutPointRow c.left.point) ∧
      h.lookup c.right.cache = some (cutPointRow c.right.point) ∧
      h.lookup c.addr = some (cutRow c (prev ((x.cuts b).map Cut.addr) i) (next ((x.cuts b).map Cut.addr) i))
  chain : SymbolicCreate.SymShortcutList h (front ((x.cuts b).map Cut.addr))
    ((x.cuts b).map Cut.symbolic) ((x.cuts b).map Cut.addr)

def SiteData.entries (s : SiteData) := s.keys.zip (s.inner.map fun v => Word.ptr v.cache)

def Data.hitPoint (x : Data) (v : Loc) :=
  v ∈ x.all ∨ ∃ c ∈ x.cuts false ++ x.cuts true, v = c.left ∨ v = c.right

def Data.hitSource (x : Data) (l : Line) :=
  (l.route = none ∧ ∀ v ∈ l.hitA, v ∈ x.all) ∨
    ∃ c ∈ x.cuts false ++ x.cuts true, l.route = some c.addr ∧
      ∀ v ∈ l.hitA, v = c.left ∨ v = c.right

theorem Data.hitSource.point {x : Data} {l : Line} (m : x.hitSource l)
    (v : Loc) (n : v ∈ l.hitA) : x.hitPoint v := by
  rcases m with ⟨_,p⟩|⟨c,mc,_,p⟩
  · exact .inl (p v n)
  exact .inr ⟨_,mc,p v n⟩

def BoundRec.stored (x : Data) (h : Heap) (b : BoundRec) : Prop :=
  b.vertex ∈ x.all ∧ h.lookup b.addr = some (boundRow b) ∧
  ∀ l ∈ b.line, l.a ∈ x.all ∧ l.b ∈ x.all ∧ h.lookup l.addr = some (lineRow l) ∧
    x.hitSource l ∧ (∀ v ∈ l.hitB, x.hitPoint v)

structure Resident (x : Data) (h : Heap) (b : Bool) : Prop where
  rows : ∀ i (hi : i < (x.archive b).length),
    let s := (x.archive b)[i]
    let ids := (x.archive b).map SiteData.addr
    h.lookup s.addr = some (siteRow s (prev ids i) (next ids i)) ∧
      s.lo.stored x h ∧ s.hi.stored x h ∧ s.closed = true ∧
      ∀ o ∈ s.owner, h.lookup o.addr = some (ownerRow o s.addr) ∧
        o.left ∈ x.all ∧ o.right ∈ x.all ∧ o.leftSrc ∈ x.all ∧ o.rightSrc ∈ x.all
  keyOrder : ∀ s ∈ x.archive b, s.keys.Forall₂
    (fun k v => v.virtual = false → k = v.point.pt.1) s.inner
  trees : ∀ s ∈ x.archive b, s.inner.Sublist (x.lane b) ∧ s.keys.length = s.inner.length ∧
    (∃ c, SplitterFast.fastSplitter.closed s.handle s.entries c s.splitterPhi s.storage) ∧
    (∀ i r, s.storage.lookup i = some r → h.lookup i = some r) ∧
    (∀ i r, s.storage.lookup i = some r → r 9 = .scalar 0 → s.handle = .ptr i → r 8 = .nil)

def SiteData.ids (s : SiteData) : List ℕ :=
  [s.addr,s.lo.addr,s.hi.addr] ++ (s.lo.line.map Line.addr).toList ++
  (s.hi.line.map Line.addr).toList ++ (s.owner.map OwnerRec.addr).toList ++ s.storage.keys.toList

theorem Cut.addr_sub (cs : List Cut) : (cs.map Cut.addr).Sublist (cs.flatMap Cut.ids) := by
  induction cs with
  | nil => exact .slnil
  | cons c cs ih => exact .cons_cons _ (.cons _ (.cons _ ih))

theorem Cut.count (cs : List Cut) : (cs.flatMap Cut.ids).length = 3*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
                    change 3+_ = _;omega

theorem Cut.tagged {h : Heap} {v : Loc} (rd : h.lookup v.cache = some (cutPointRow v.point)) :
    SymbolicCreate.TaggedPointRow h v.cache v.point := ⟨_,rd,rfl,rfl,rfl⟩

theorem Cut.no_ptr {p : TaggedPoint} {j : Fin 10} {a : ℕ} (e : cutPointRow p j = .ptr a) :
    False := by fin_cases j <;> simp [cutPointRow] at e

def Data.ids (x : Data) (root : ℕ) :=
  root :: (x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node ++
    (x.cuts false ++ x.cuts true).flatMap Cut.ids ++ x.both.flatMap SiteData.ids)

structure Graph (x : Data) (root : ℕ) (h : Heap) : Prop where
  header : h.lookup root = some (headerRow x)
  lanes : ∀ b, Lane x h b
  resident : ∀ b, Resident x h b
  unique : (x.ids root).Nodup
  cover : h.keys = (x.ids root).toFinset
  partition : core.owns (.ptr root) h
  hull : x.hull ⊆ x.all
  simple : (x.hull.map Loc.addr).Nodup
  incident : ∀ v ∈ x.all, ∀ i ∈ v.incident, ∃ s ∈ x.both, i = s.addr ∧
    (s.lo.vertex.addr = v.addr ∨ s.hi.vertex.addr = v.addr ∨ v ∈ s.inner)
  shortcut : ∀ v ∈ x.all, ∀ i ∈ v.shortcut, i ∈ (x.cuts v.side).map Cut.addr
  targets : ∀ i r, h.lookup i = some r → ∀ j a, r j = .ptr a →
    a ∈ h.keys ∨ ∃ v ∈ x.all, i = v.addr ∧ j = 0 ∧ v.base = some a

/-- The older search through adjacent site headers uses direct locator
anchors. The spine instead reads the contact ports of the owner index. -/
def Data.Anchored (x : Data) : Prop :=
  ∀ s ∈ x.both, ∀ v ∈ s.lo.vertex :: s.hi.vertex :: s.inner, v.incident.isSome

/-- No cached pointers to payload headers. Trimming or transferring a
splitter can then leave every interior locator unchanged. -/
def Data.Unanchored (x : Data) : Prop :=
  ∀ v ∈ x.all, v.incident = none

end DCH.Unified.Merger.DisjointCore
