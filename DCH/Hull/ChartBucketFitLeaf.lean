module

public import DCH.Hull.ChartBucketFitLogical
import Mathlib.Tactic

/-! Lift the whole old table across the registration of a fresh
terminal. Every retained child has a seat in the restricted heap.
Its bounds and descriptor remain paired at every list position. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}

structure Growth (c post : Config) (next : ℕ) : Prop where
  blank : ¬c.active next
  active : ∀i,post.active i ↔ i=next ∨ c.active i
  tag : post.tag=c.tag
  address : ∀i,c.active i → post.page i=c.page i
  back : ∀i,c.active i → post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)

theorem Growth.seat (g : Growth c post next) (old : Seat c h fb y n) (keep : Preserves h k) :
    Seat post k fb y n := by
  obtain ⟨live,⟨row,rd,tip,back⟩,ready⟩ := old.mono keep
  refine ⟨(g.active _).mpr (Or.inr live),?_,?_⟩
  · rw [g.address _ live,g.back _ live];exact ⟨row,rd,tip,back⟩
  · rw [g.tag,g.address _ live];exact ready

theorem Growth.located (g : Growth c post next) (old : Located c h fb keys p e) (keep : Preserves h k) :
    Located post k fb (Function.update keys next n) p e := by
  obtain ⟨y,rfl,seat,ptr⟩ := old
  refine ⟨y,?_,?_,?_⟩
  · simp only [PairPage.item,PairPage.name,g.tag]
  · rw [Function.update_of_ne (show y.1≠next from fun eq => g.blank (eq ▸ seat.live))]
    exact g.seat seat keep
  · rw [g.address _ seat.live];exact ptr.mono (NavigationSpliceRepack.projected keep)

theorem Growth.list (g : Growth c post next)
    (old : List.Forall₂ (Located c h fb keys) cs es) (keep : Preserves h k) :
    List.Forall₂ (Located post k fb (Function.update keys next n)) cs es := by
  induction old with
  | nil => exact .nil
  | cons row _ ih => exact .cons (g.located row keep) ih

theorem Growth.term (g : Growth c post (epoch.tree.fresh+1)) (old : Coverage c h epoch fb root)
    (keep : Preserves h k) (new_ : Seat post k fb (epoch.tree.fresh+1,x) n) :
    Coverage post k (terminal epoch x) fb root := by
  intro i hi ne
  rcases (g.active i).mp hi with eq|live
  · subst i
    exact ⟨_,n,rfl,new_,by simp only [terminal,LeafPage.leaf,LeafPage.tree,First.reserve,Function.update_self]⟩
  obtain ⟨y,l,rfl,seat,ext_⟩ := old i live ne
  refine ⟨y,l,rfl,g.seat seat keep,?_⟩
  exact (Function.update_of_ne (fun (eq : y.1=epoch.tree.fresh+1) => g.blank (eq ▸ live))
    (Sentinels.Symbolic.self 0 (epoch.tree.fresh+1,x)) epoch.tree.extents).trans ext_

theorem fresh_seat {j : ℕ} (tag : post.tag=c.tag)
    (available : LeafPage.Available c.tag fb k x (post.page next) n)
    (actual : Seat post h fb (next,x) j) (keep : Preserves k h)
    (read : Held (Arena.project h) (post.page next) 3 (.ptr d)) :
    Seat post k fb (next,x) n ∧ Held (Arena.project k) (post.page next) 3 (.ptr d) := by
  obtain ⟨row,old,leaf,back⟩ := actual.page
  obtain ⟨_,b,pg,ptr,_⟩ := (available.bound (fun _ : ℕ => post.page next) (fun _ => n) 0 rfl rfl).indexed _
    List.mem_cons_self
  obtain rfl := descriptor (b:=b) read ⟨_,NavigationSpliceRepack.projected keep _ _ pg,ptr⟩
  obtain ⟨w,rd,rfl⟩ := LeafPage.Numeric.physical pg
  obtain rfl := Option.some.inj ((keep _ _ rd).symm.trans old)
  rw [←tag] at available
  exact ⟨⟨actual.live,⟨_,rd,leaf,back⟩,available⟩,_,LeafPage.data rd,ptr⟩

theorem absent (g : Growth c post next) (old : List.Forall₂ (Located c h fb keys) cs es)
    (keep : Preserves h k) (seat : Seat post k fb (next,x) n)
    (ptr : Held (Arena.project k) (post.page next) 3 (.ptr d)) :
    d∉cs.map Cell.descriptor := by
  induction old with
  | nil => simp
  | @cons a e cs _ row _ ih =>
    obtain ⟨y,rfl,prior,link⟩ := row
    have diff : next≠y.1 := fun eq => g.blank (eq.symm ▸ prior.live)
    have active := g.seat prior keep
    have ne : d≠a.descriptor := distinct seat active diff ptr (by
      rw [g.address _ prior.live]
      exact link.mono (NavigationSpliceRepack.projected keep))
    simp [ne,ih]

theorem nodup {xs ys : List ℕ} {d e : ℕ} (o : Ordering)
    (nd : (xs++d::ys).Nodup) (absent_ : e∉xs++d::ys) :
    (xs++older o d e::newer o d e::ys).Nodup := by
  have clean : (xs++e::d::ys).Nodup := List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨absent_,nd⟩)
  by_cases before : o=.lt
  · simpa only [older,newer,before,↓reduceIte] using clean
  simp only [older,newer,before,↓reduceIte]
  exact ((List.Perm.swap d e ys).append_left xs).nodup_iff.mp clean

theorem placed {a b : ℕ} {f : Entry} (o : Ordering) (n : ℕ)
    (old : Located c h fb keys p e) (new_ : Located c h fb keys ⟨a,b⟩ f) :
    Located c h fb keys ⟨p.address,older o p.descriptor b⟩ (left o e f) ∧
    Located c h fb keys ⟨n,newer o p.descriptor b⟩ (right o e f) := by
  by_cases h : o=.lt
  · simp only [older,newer,left,right,h,↓reduceIte];exact ⟨new_,old⟩
  · simp only [older,newer,left,right,h,↓reduceIte];exact ⟨old,new_⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
