module

public import DCH.Hull.ChartBucketRisePatchRemain
import Mathlib.Tactic

/-! The parent owns only the fork records and one navigation node per tip. The numeric and historical endpoint records at tips live in the child’s area. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
open PageCollectMachine (items)

/-- Addresses consumed or returned when a pair of wrappers is joined. -/
structure Ports where
  node : ℕ
  descriptor : ℕ
  low : ℕ
  high : ℕ
  first : ℕ
  last : ℕ
  root : ℕ

def Ports.pair (L R : Ports) (n d y : ℕ) : Ports :=
  ⟨n,d,L.low,R.high,L.first,R.last,y⟩

def branchArea (n d x y : ℕ) := Insert.insert n (touch ∅ d x y)

/-- The tip interface is visible without access to any row in the parent. -/
structure Supply (addr slot : α → ℕ) (fb : Row) (tag : Point → ℕ) (h : Rows 4)
    (e : Item α) (p : Ports) (arg : ℕ) : Prop where
  port : slot e.data=arg
  desc : h.lookup p.descriptor=some (descRow p.first p.last p.root)
  lower : h.lookup p.first=some (keyRow (endpoint e.lo))
  upper : h.lookup p.last=some (keyRow (endpoint e.hi))
  dir : Stored (fun c => addr c.data) h (directory (Page.tip e)) p.root
  low : KeyAt h fb p.low e.lo
  high : KeyAt h fb p.high e.hi
  cut : CutAt h fb arg (.key e.lo)
  valid : (∀z∈e.lo.origin,z.Valid tag) ∧ ∀z∈e.hi.origin,z.Valid tag

/-- Layout of the mutable subheap only. In the zipper construction,
the one changed child no longer needs to satisfy the old tip interface. -/
inductive Foot (addr : α → ℕ) (src : Item α → Ports → ℕ → Prop) (h : Rows 4) :
    Page α → Ports → Finset ℕ → Prop
  | tip {e : Item α} {p : Ports} {arg : ℕ}
      (read_ : h.lookup p.node=some (terminal p.descriptor (addr e.data) arg))
      (bound : src e p arg) :
      Foot addr src h (.tip e) p {p.node}
  | fork {l r : Page α} {L R : Ports} {A B : Finset ℕ} {n d x y : ℕ}
      (left : Foot addr src h l L A) (right : Foot addr src h r R B)
      (site : Site h n d x y L.node R.node)
      (sep : h.lookup x=some (sepRow L.high R.low))
      (desc : h.lookup d=some (descRow L.first R.last y))
      (num : h.lookup y=some (route l r L.root R.root))
      (off : Disjoint (branchArea n d x y) (A∪B))
      (apart : Disjoint A B) :
      Foot addr src h (.link l r) (L.pair R n d y) (branchArea n d x y ∪ (A ∪ B))

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}

theorem Supply.mono (s : Supply addr slot fb tag h e p arg) (keep : Kept h k) :
    Supply addr slot fb tag k e p arg :=
  ⟨s.port,keep _ _ s.desc,keep _ _ s.lower,keep _ _ s.upper,s.dir.mono keep,
    keep_key s.low keep,keep_key s.high keep,s.cut.mono keep,s.valid⟩

theorem Foot.live (lay : Foot addr src h l p A) : A⊆h.keys := by
  induction lay with
  | tip read_ _ => exact Finset.singleton_subset_iff.mpr (Finmap.mem_of_lookup_eq_some read_)
  | fork _ _ site sep desc num _ _ il ir =>
    apply Finset.union_subset _ (Finset.union_subset il ir)
    exact Finset.insert_subset (Finmap.mem_of_lookup_eq_some site.nav)
      (Finset.insert_subset (Finmap.mem_of_lookup_eq_some desc)
        (Finset.insert_subset (Finmap.mem_of_lookup_eq_some sep)
          (Finset.insert_subset (Finmap.mem_of_lookup_eq_some num) (Finset.empty_subset _))))

theorem Foot.move (lay : Foot addr src h l p A) (same : ∀i∈A,k.lookup i=h.lookup i)
    (provide : ∀e∈PageCollectMachine.items l,∀v arg,src e v arg → dst e v arg) : Foot addr dst k l p A := by
  induction lay with
  | tip read_ bound =>
    exact .tip ((same _ (by simp)).trans read_) (provide _ List.mem_cons_self _ _ bound)
  | @fork l r L R A B n d x y left right site sep desc num off sep_ il ir =>
    have nav := (same n (by simp [branchArea])).trans site.nav
    have cut := (same x (by simp [branchArea,touch])).trans sep
    have header := (same d (by simp [branchArea,touch])).trans desc
    have route_ := (same y (by simp [branchArea,touch])).trans num
    have pair : Site k n d x y L.node R.node :=
      ⟨nav,⟨_,_,header⟩,⟨_,_,cut⟩,⟨_,route_⟩,site.distinct,site.separate⟩
    refine .fork (il ?_ ?_) (ir ?_ ?_) pair cut header route_ off sep_
    · exact fun i hi => same _ (Finset.mem_union_right _ (Finset.mem_union_left _ hi))
    · exact fun e he => provide e (List.mem_append_left _ he)
    · exact fun i hi => same _ (Finset.mem_union_right _ (Finset.mem_union_right _ hi))
    · exact fun e he => provide e (List.mem_append_right _ he)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
