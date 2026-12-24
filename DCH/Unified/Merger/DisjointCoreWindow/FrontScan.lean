module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningAccount
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningModel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open Opening SideQueue CutList RetireQueue TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

def frontWindowRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (win 8) (guardedEditRoutine flip) openWindowRoutine

/-- Physical postcondition of the edit and the header scan. The historical
bands and the routed sites are kept separate until their alignment is proved. -/
structure Scanned (r : ℕ) (I J : Inputs) (K G : Finset Point) (b flip : Bool)
    (p : Point) (xs : List Point) (u u' : Name) (f : Heap) (x data : Data)
    (a : Anchors) (lo hi : Loc) (zs ys : List SiteData) (v q s t : Mem)
    (m : ℕ) (gone : Finset ℕ) : Prop where
  edit : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v q s
  batch : Batch t.heap (ends s) 32 (side zs (!b)) ys m gone
  log : Effect s.heap t.heap (side zs (!b)) gone
  kept : Preserved s t
  frame : Opening.Physical x data r a lo hi f s t ys gone (side zs (!b))
  paths : ∀ d, (data.lane d).map Loc.point = source J G d ∧
    (∃ j, Tagged t.heap (data.lane d) j) ∧ ∀ z ∈ data.lane d, Live t.heap z
  uniform : ∀ z ∈ ys, z.polarity = !b
  geometry : ∀ᶠ τ in levels, History.Present τ I J K G b flip p xs x a lo hi
  run : openWindowRoutine.Runs s t 2673 s.size
  size : t.size + gone.card + ((side zs b).flatMap SiteData.ids).length = q.size
  reserve : archiveReserve ys = archiveReserve (side zs (!b)) + surcharge m

variable {D : Directory} {s : Mem} {r cost : ℕ} {I J : Inputs}
  {K G : Finset Point} {u : Name} {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap}

theorem frontWindowRoutine_physical (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (dir : DirStored10 D f I.points) (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t w v q mid x data a lo hi zs ys u' m gone,
      (frontWindowRoutine flip).Runs s t w
        (C_core * volume I + C_win_space * (1+xs.length) + f.keys.card) ∧
      Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q mid t m gone ∧
      DirStored10 D t.heap I.points ∧
      w + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
        archiveReserve ys ≤ x.reserve + (2674 + (C_edit + fixedCost + 46 + 8)) * (1+xs.length) +
          surcharge m := by
  obtain ⟨mid,w,v,q,x,data,a,lo,hi,zs,u',one,out,pay⟩ :=
    guardedEditRoutine_runs rep fixed edit part cur root input
  obtain ⟨t,ys,m,gone,two,save,batch,log⟩ := openWindowRoutine_runs out
  have frame := physical out save batch log
  refine ⟨t,2674+w,v,q,mid,x,data,a,lo,hi,zs,ys,u',m,gone,
    (Routine.seq_runs (win 8) one two).mono (by omega) (max_le le_rfl one.output_size),
    ⟨out,batch,log,save,frame,paths out log,fun _ mem => batch.uniform out.station.uniform mem,
      History.present out,two,by rw [log.count,out.station.released.1],batch.reserve⟩,
      ⟨?_,dir.2⟩,batch.bill pay⟩
  obtain ⟨_,_,_,_,sp,sep,_⟩ := frame.frame
  intro z mz
  obtain ⟨row,lk,l,r⟩ := dir.1 _ mz
  have ne := Finmap.mem_of_lookup_eq_some lk
  rw [sp.eq,Finmap.lookup_union_right (show D.base z ∉ _ from
    fun hit => sp.sep _ hit (Finmap.mem_union.mpr (.inr ne))),
    Finmap.lookup_union_right (show D.base z ∉ _ from fun hit => sep _ hit ne)]
  exact ⟨row,lk,l,r⟩

end DCH.Unified.Merger.DisjointCoreWindow
