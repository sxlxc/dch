module

public import DCH.Hull.ChartBucketFitImages
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Excluding the current image rows suffices to extract the immutable
routing footprint. The remaining mutable addresses cannot hold a
directory key, a terminal, or a reference to a directory key. -/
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

open PairPage (Opaque mask mask_lookup mask_keys mask_keep mask_project hidden)
open PageEditMachine (Ref)

structure Guarded (h : Rows 4) (S : Finset ℕ) : Prop where
  shield : Opaque h S
  clear : ∀i∈S,∀v,h.lookup i=some v → v 0=.nil → v 2=.nil
  link : ∀i∈S,∀v,h.lookup i=some v → ∀j,v 0=.ptr j → ∀w,h.lookup j=some w → ∀x,w 0≠.scalar x

structure Closed (c : Config) (m : Fleet) (h : Rows 6) : Prop where
  allocated : ∀i,c.active i → c.page i∈c.pages
  guarded : Guarded (Arena.project h) (hidden c m)
  shield : Opaque (Arena.project h) (c.area m)

theorem closed (old : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (pub : Public c h) : Closed c m (mask h (images c m)) := by
  let heap := Arena.project (F:=4) (mask h (images c m))
  have keep : PageEditMachine.Kept heap (Arena.project h) :=
    NavigationSpliceRepack.projected (mask_keep _ _)
  have shape (j) (hj : j∈hidden c m) (v) (rd : heap.lookup j=some v) :
      (∀x,v 0≠.scalar x ∧ v 1≠.scalar x) ∧ (v 0=.nil → v 2=.nil) ∧
        ∀i,v 0=.ptr i → ∀w,heap.lookup i=some w → ∀x,w 0≠.scalar x := by
    obtain ⟨inside,off⟩ := Finset.mem_sdiff.mp hj
    rcases Finset.mem_union.mp inside with region|registry
    · obtain ⟨p,hp,mem⟩ := Finset.mem_biUnion.mp region
      rcases Finset.mem_insert.mp mem with rfl|more
      · exact False.elim (off hp)
      rcases Finset.mem_insert.mp more with rfl|image
      · have base := old.fleet.slots p hp
        obtain ⟨row,read,root_,head,list,_⟩ := base.header
        obtain rfl := Option.some.inj ((keep _ _ rd).symm.trans (LeafPage.data read))
        refine ⟨?_,fun eq => list.trans (vacant base.state (root_.symm.trans eq)),?_⟩
        · intro x
          change row 0≠.scalar x ∧ row 1≠.scalar x
          rw [root_,head]
          unfold Incremental.ResidentBase.Image.root Incremental.ResidentBase.Image.head
          cases (m p).image.chart.tree <;> cases (m p).image.chart.rows <;>
            simp [Columns.TreeMachine.root,Arena.front]
        · intro i ptr w hit
          have mem : i∈images c m := Finset.mem_biUnion.mpr
            ⟨p,hp,target base.state (root_.symm.trans ptr)⟩
          unfold heap at hit
          rw [mask_project,mask_lookup,ite_eq_left mem] at hit
          contradiction
      · have mem : j∈images c m := Finset.mem_biUnion.mpr ⟨p,hp,image⟩
        unfold heap at rd
        rw [mask_project,mask_lookup,ite_eq_left mem] at rd
        contradiction
    · have plain := PairPage.registry_plain (c:=c) old
      refine ⟨plain.opaque _ registry _ (keep _ _ rd),?_⟩
      rcases plain _ registry _ (keep _ _ rd) with ⟨nil_,_,clear⟩|⟨i,_,_,_,first,_,hit,ptr⟩
      · refine ⟨fun _ => clear,?_⟩
        intro j eq;cases nil_.symm.trans eq
      · refine ⟨fun eq => Word.noConfusion (first.symm.trans eq),?_⟩
        intro j eq w next x scalar
        obtain rfl := Word.ptr.inj (first.symm.trans eq)
        obtain rfl := Option.some.inj (hit.symm.trans (keep _ _ next))
        cases ptr.symm.trans scalar
  refine ⟨old.allocated,⟨fun i hi v rd => (shape i hi v rd).1,
    fun i hi v rd => (shape i hi v rd).2.1,fun i hi v rd => (shape i hi v rd).2.2⟩,?_⟩
  intro j hj v rd x
  by_cases mem : j∈c.pages
  · obtain ⟨row,read,ptr,_⟩ := (old.fleet.slots _ mem).ports
    obtain rfl := Option.some.inj ((keep _ _ rd).symm.trans (LeafPage.data read))
    exact ⟨pub _ mem _ read _,fun eq => Word.noConfusion (ptr.symm.trans eq)⟩
  · exact (shape j (Finset.mem_sdiff.mpr ⟨hj,mem⟩) _ rd).1 _

section
variable {g : Rows 4} {S : Finset ℕ} {i k : ℕ} {v : Fin 4→Word}
variable {tag : Point→ℕ} {α : Type} {addr label : α→ℕ}

theorem Guarded.terminal (p : Guarded g S) (rd : g.lookup i=some v)
    (nil_ : v 0=.nil) (ptr : v 2=.ptr j) : (mask g S).lookup i=some v := by
  have off : i∉S := fun hi => Word.noConfusion ((p.clear _ hi _ rd nil_).symm.trans ptr)
  rw [mask_lookup,ite_eq_right off,rd]

theorem Guarded.refer (p : Guarded g S) (rd : g.lookup i=some v)
    (ptr : v 0=.ptr j) {w x} (read : g.lookup j=some w) (num : w 0=.scalar x) :
    (mask g S).lookup i=some v := by
  have off : i∉S := fun hi => p.link _ hi _ rd _ ptr _ read _ num
  rw [mask_lookup,ite_eq_right off,rd]

theorem Guarded.query (p : Guarded g S) {handle : BTree.Child α→ℕ} {t}
    (v : BTree.Addressed.DirectoryMachine.Stored handle g t i) :
    BTree.Addressed.DirectoryMachine.Stored handle (mask g S) t i := by
  induction v with
  | tip cell => exact .tip (p.terminal cell rfl rfl)
  | fork q value cell _ _ l r => exact .fork q value (p.shield.first cell rfl) l r

theorem Guarded.ref (p : Guarded g S) {t} (v : Ref addr g t i) : Ref addr (mask g S) t i := by
  obtain ⟨l,r,root,rd,lo,hi,q⟩ := v.read
  exact ⟨l,r,root,p.refer rd rfl lo rfl,p.shield.first lo rfl,p.shield.first hi rfl,p.query q⟩

theorem Guarded.index (p : Guarded g S) {t w}
    (v : PageSeekMachine.Stored addr label fb tag g t i j w) :
    PageSeekMachine.Stored addr label fb tag (mask g S) t i j w := by
  induction v with
  | tip rd raw valid ref => exact .tip (p.terminal rd rfl rfl) (p.shield.cut raw) valid (p.ref ref)
  | fork cut valid rd ref _ _ l r =>
    obtain ⟨a,b,aux,key,rest⟩ := cut
    exact .fork (p.shield.cut ⟨a,b,aux,key,rest⟩) valid (p.refer rd rfl key rfl)
      (p.ref ref) l r

theorem Guarded.sidecar (p : Guarded g S) {st}
    (v : NavigationSidecar.At addr label fb tag g st i j k) :
    NavigationSidecar.At addr label fb tag (mask g S) st i j k := by
  obtain ⟨a,d,key,read,nav,l,r,site,vl,vr⟩ := v.get
  exact ⟨a,d,key,p.shield.second read rfl,p.index nav,p.shield.cut l,p.shield.cut r,p.shield.hold l site,vl,vr⟩


end

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
