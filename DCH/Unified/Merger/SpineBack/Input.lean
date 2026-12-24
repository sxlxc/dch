module
public import DCH.Unified.Merger.SpineBack.Transfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open DisjointCoreBack DisjointCoreFront MergerCharges
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (values delivered Returned)

/-- The placement is exact on the underlying core. Only the physical heap
is partitioned from the actual output of the banked site splicer. -/
structure Correspondence (d : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (side : Bool) (q : Point) (L : List Point) (J : Inputs) (G : Finset Point)
    (flip : Bool) (u u' : Name) (k workFront workTP : ℕ) (p : Plan) (f : Heap) (w : Window)
    extends Stages p where
  edit : PerturbedEdit I K side q L J G flip
  old : Data
  prior : Heap
  detached : Heap
  threadedHeap : Heap
  logic : Logical old I K u
  price : k = charge I old
  root : p.hull.root = r
  dir : DirStored10 d f J.points
  events : ∀ᶠ t in levels, ScheduleAt p.events t (painted t I K) (painted t J G)
  isolated : Isolation p
  siteFrame : SiteFrame p w.ids
  rows : ∀ qs rs H, Joined p qs rs H →
    ∃ h y g placed tab scale, Partition p H h f ∧ Repair d I J K G q u u' p y g ∧
      Placement g placed y.all.toFinset tab ∧ Mask placed (w.clean h) (schedule y) ∧
      (∀ v ∈ y.all, OwnerSlots y v (tab v)) ∧ Origins.Exact y tab ∧
      HitIndex y tab ∧ HitBalance.Complete y tab ∧
      Transfer side old y tab w I J K G prior detached threadedHeap p.frame (w.clean h) ∧
      w.routes (p.hull.heap (values d J G u') (delivered I J q) h) ∧
      Locality y w I J G L p scale ∧
      Nonempty (SpineFees I J L old y workFront workTP (p.units qs rs) scale) ∧
      ∀ᶠ t in levels, Renewal p old y (painted t I K) (painted t J G) t

structure SpineBackInput (d : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (side : Bool) (q : Point) (L : List Point) (J : Inputs) (G : Finset Point)
    (flip : Bool) (u u' : Name) (k workFront workTP : ℕ) (p : Plan) (f : Heap) (w : Window)
    extends Correspondence d r I K side q L J G flip u u' k workFront workTP p f w where
  stored : w.fresh ⊆ (p.west.fresh ++ p.east.fresh).map SiteData.addr
  saved : ArchivePath.State
  hand : Handoff w saved r detached threadedHeap
  fringe : ∃ a lo hi rows, ∀ᶠ t in levels,
    Seek.Witness t I J K G side flip q L old a lo hi prior rows

variable {d : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {q : Point}
  {side flip : Bool} {L : List Point} {u u' : Name} {p : Plan}
  {k workFront workTP : ℕ} {f : Heap} {w : Window}

def SpineBackInput.ofStages (a : Correspondence d r I K side q L J G flip u u' k workFront workTP p f w)
    {s : ArchivePath.State} {rows fresh : List (Bool × SiteData)} {anchors : Anchors} {lo hi : Loc}
    (unlinked : Extract.Unlinked a.old r a.prior a.detached w.left (Extract.ids rows) w.right)
    (saved : Extract.Saved s a.prior r w.left (Extract.ids rows) w.right)
    (fr : ∀ᶠ t in levels, Seek.Witness t I J K G side flip q L a.old anchors lo hi a.prior rows)
    (links : TwoPhaseEngine.Links a.threadedHeap (fresh.map Prod.snd))
    (order : w.sites.mid = fresh.map Prod.snd)
    (stored : w.fresh ⊆ (p.west.fresh ++ p.east.fresh).map SiteData.addr) :
    SpineBackInput d r I K side q L J G flip u u' k workFront workTP p f w :=
  ⟨a,stored,s,compatible unlinked saved links order,anchors,lo,hi,rows,fr⟩

theorem SpineBackInput.last (a : SpineBackInput d r I K side q L J G flip u u' k workFront workTP p f w)
    (qs rs H) (done : Joined p qs rs H) :
    ∃ h, ReadyAt p flip (values d J G u') (delivered I J q) H h f := by
  obtain ⟨h,_,_,_,_,_,sp,b,placed,mask,_⟩ := a.rows _ _ _ done
  obtain ⟨t,boxes⟩ := sp.read done a.isolated a.toStages
  obtain ⟨path,ready,one⟩ := b.ready a.edit
  have low : Hull.Low _ h := readLow mask
  have first := Hull.placedLow b.layout placed
  exact ⟨h,low.route (first.route path),t,boxes,low.ready (first.ready ready),one⟩

end DCH.Unified.Merger.SpineBack
