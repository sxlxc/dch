module
public import DCH.Unified.Merger.DisjointCore.Reach
public import DCH.Unified.Merger.DisjointCore.Archive
public import DCH.Unified.Merger.DisjointCore.Budget
public import DCH.Unified.Merger.TieBookWrapper.Promotion
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open PerturbCmp Filter
open TieBookWrapper (volume Padded padded paddedVisible)

abbrev painted := PosState.painted

def Data.reserve (x : Data) := archiveReserve (x.archive false) + archiveReserve (x.archive true)

def OwnerRec.src (o : OwnerRec) (d : Bool) := if d then o.rightSrc else o.leftSrc
def OwnerRec.dst (o : OwnerRec) (d : Bool) := if d then o.right else o.left

/-- A jump is the directed source-to-contact arc of a live mixed hull edge.
The indices name actual source records, including the destination. -/
def Data.Bypasses (x : Data) : Prop :=
  ∀ b i d j, x.jump b i d = some j →
    ∃ s ∈ x.both, ∃ o ∈ s.owner, o.left.side ≠ o.right.side ∧
      (∃ pre post, x.hull = pre ++ o.left :: o.right :: post) ∧
      x.discoverable b (o.dst d) s ∧
      (x.lane b)[i]? = some (o.src d) ∧ (x.lane b)[j]? = some (o.dst d)

theorem Data.bypasses_empty (x : Data) (nil : ∀ b i d, x.jump b i d = none) :
    x.Bypasses := by
  intro b i d j hit
  rw [nil] at hit
  contradiction

/-- Every ordinary payload is a contiguous source slice. Splitter pointers
leaving its storage must be payload references, even across later edits. -/
structure Data.SiteIndex (x : Data) : Prop where
  span : ∀ b, ∀ s ∈ x.archive b, s.owner = none →
    ∃ xs ys, x.lane b = xs ++ s.inner ++ ys ∧ (s.inner ++ ys).head? = some s.lo.vertex ∧
      (xs ++ s.inner).getLast? = some s.hi.vertex
  targets : ∀ b, ∀ s ∈ x.archive b, ∀ i row, s.storage.lookup i = some row →
    ∀ j a, row j = .ptr a → a ∈ s.storage.keys ∨ ∃ k, (k,Word.ptr a) ∈ s.entries

def Data.segment (x : Data) (d : Bool) (v a b : Loc) :=
  a = v ∧ ∃ pre post, x.lane d = pre ++ a :: b :: post

structure Logical (x : Data) (I : Inputs) (H : Finset Point) (u : Point → ℕ) : Prop where
  legal : I.Legal
  sources : ∀ b, (x.lane b).map Loc.point = source I H b
  names : ∀ p ∈ I.visible, ∃ v ∈ x.lane (Tie.leader I H p),
    v.point = real H (Tie.leader I H p) p ∧ v.addr = u p
  publicOrder : ∃ a b c d e f : Loc, d.base = none ∧ d ∈ x.hull ∧
    x.hull.map Loc.addr = [a.addr,b.addr,c.addr] ++ I.visible.map u ++ [d.addr,e.addr,f.addr]
  cuts : ∀ b, (x.cuts b).length ≤ (x.lane b).length
  capacity : slots x.both ≤ 256*volume I
  bypasses : x.Bypasses
  index : x.SiteIndex
  oriented : ∀ d, ∀ s ∈ x.archive d, ∀ b ∈ [s.lo, s.hi], b.kind = .established →
    ∀ l ∈ b.line, ∀ a ∈ l.hitA, ∀ c ∈ l.hitB,
      x.segment (!d) a a c ∨ ∃ k ∈ x.cuts (!d), k.left = a ∧ k.right = c
  cert : ∀ᶠ t in levels, Certificate t (painted t I H) x

structure Bases (d : Directory) (I : Inputs) (x : Data) (h : Heap) : Prop where
  outside : ∀ p ∈ I.points, d.base p ∉ h.keys
  inj : Set.InjOn d.base (↑I.points : Set Point)
  realBase : ∀ v ∈ x.all, ∀ a ∈ v.base, v.point.pt ∈ I.points ∧ a = d.base v.point.pt

structure DraftRep (d : Directory) (root : ℕ) (I : Inputs) (H : Finset Point)
    (u : Point → ℕ) (phi : ℕ) (owned : Rows 10) : Prop where
  layout : ∃ x : Data, Graph x root owned ∧ Logical x I H u ∧ Bases d I x owned ∧
    phi = MergerCharges.priced extra_core I x.selected x.reserve

variable {d e : Directory} {r : ℕ} {I : Inputs} {H : Finset Point}
  {u : Point → ℕ} {k : ℕ} {h : Heap} {x : Data}

theorem Logical.geometry (l : Logical x I H u) :
    ∀ᶠ t in levels, Padded I (painted t I H) ∧ Certificate t (painted t I H) x ∧
      ∃ a b : List Point, a.length = 3 ∧ b.length = 3 ∧
        x.hull.map (Loc.eval t) = a ++ I.visible.map (Tie.image t.2 ∘ Tie.key I H) ++ b := by
  filter_upwards [padded l.legal H,l.cert,paddedVisible I H] with t good cert out
  obtain ⟨a,b,la,lb,eq⟩ := out
  exact ⟨good,cert,a,b,la,lb,cert.hull.trans eq⟩

theorem Logical.size (l : Logical x I H u) : x.all.length ≤ 8*volume I := by
  have len (b : Bool) := congrArg List.length (l.sources b)
  have a := len false
  have b := len true
  simp [source,CertRefine.PerturbBridge.wrap] at a b
  rw [Data.all,List.length_append,volume]
  omega

theorem inAll {v : Loc} {b : Bool} (m : v ∈ x.lane b) : v ∈ x.all := by
  cases b
  · exact List.mem_append_left _ m
  · exact List.mem_append_right _ m

namespace DraftRep
variable (rep : DraftRep d r I H u k h)
include rep

theorem root_mem : r ∈ h.keys := by
  obtain ⟨_,g,_⟩ := rep.layout
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some g.header)

theorem room : h.keys.card + volume I ≤ C_core * volume I := by
  obtain ⟨_,g,l,_⟩ := rep.layout
  exact g.space l.size (by rw [Data.all,List.length_append,List.length_append]
                           exact Nat.add_le_add (l.cuts false) (l.cuts true)) l.capacity

theorem live_space : h.keys.card ≤ C_core * volume I :=
  (Nat.le_add_right ..).trans rep.room

theorem base_disjoint :
    (∀ p ∈ I.points, d.base p ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,_,dir,_⟩ := rep.layout
  exact ⟨dir.outside,dir.inj⟩

theorem locator_base : ∀ p ∈ I.visible, ∃ row, h.lookup (u p) = some row ∧
    row 0 = .ptr (d.base p) ∧ row 4 = TieBookWrapper.bit (Tie.leader I H p) := by
  obtain ⟨x,g,l,dir,_⟩ := rep.layout
  intro p mp
  obtain ⟨v,m,hp,addr⟩ := l.names p mp
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨side,empty,_,a,b,_,lk⟩ := (g.lanes _).cells i hi
  have nonempty : (x.lane (Tie.leader I H p))[i].base ≠ none := by
    rw [Ne,empty,Loc.virtual,hp,real]
    split_ifs <;> simp
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp nonempty
  have base := (dir.realBase _ (inAll m) j hj).2
  rw [hp] at base
  refine ⟨_,addr ▸ lk,?_,?_⟩
  · change optPtr _ = _
    rw [hj,base]
    rfl
  exact congrArg TieBookWrapper.bit side

end DraftRep

end DCH.Unified.Merger.DisjointCore
