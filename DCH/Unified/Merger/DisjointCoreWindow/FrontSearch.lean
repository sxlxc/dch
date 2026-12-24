module
public import DCH.Unified.Merger.DisjointCoreWindow.FrontHandoff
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

open DisjointCoreTwoPhase SearchBounds

private theorem omitRows (h : Heap) (is : List ℕ) :
    ∃ g : Heap, CertRefine.Seed.Contains g h ∧ (∀ i ∈ g, i ∉ is) ∧
      ∀ i ∉ is, g.lookup i = h.lookup i := by
  induction is with
  | nil => exact ⟨h,fun _ _ lk => lk,by simp,fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨g,sub,off,keep⟩ := ih
    refine ⟨g.erase i,?_,?_,?_⟩
    · intro j r lk
      have eq := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1
      rw [Finmap.lookup_erase_ne eq] at lk
      exact sub _ _ lk
    · intro j hit
      obtain ⟨ne,m⟩ := Finmap.mem_erase.mp hit
      exact fun mem => (List.mem_cons.mp mem).elim ne (off _ m)
    intro j hit
    rw [List.mem_cons,not_or] at hit
    rw [Finmap.lookup_erase_ne hit.1,keep _ hit.2]

open Opening SideQueue CutList RetireQueue
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}
variable (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
include out

theorem Scanned.search {d : WindowData} (eq : d.lane = data.lane) :
    ∃ br : SearchBracket d, Full br ∧
      saved (phaseView t) (Emit.source 4) = br.westWindow.loPtr ∧
      saved (phaseView t) (Emit.source 5) = br.westWindow.hiPtr ∧
      saved (phaseView t) (Emit.source 6) = br.eastWindow.loPtr ∧
      saved (phaseView t) (Emit.source 7) = br.eastWindow.hiPtr ∧
      ∃ phy, CertRefine.Seed.Contains phy t.heap ∧
        (∀ i ∈ phy, i ∉ ys.flatMap SiteData.ids) ∧ br.Stored phy ∧ br.fence.cut phy = phy := by
  obtain ⟨phy,sub,off,keep⟩ := omitRows t.heap (ys.flatMap SiteData.ids)
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.edit.edit.routed.result
  have away (j) (l : Loc) (mem : l ∈ data.lane j) : l.node ∉ ys.flatMap SiteData.ids := by
    intro hit
    have old := ((out.batch.exact out.edit.queue.1.unique).2 _).mp hit
    obtain ⟨z,mz,here⟩ := List.mem_flatMap.mp old.1
    obtain ⟨y,my,_,rfl⟩ := mem_side.mp mz
    obtain ⟨z,orig,rfl⟩ := List.mem_map.mp (route.order.subset my)
    exact (lane_safe out.edit.edit j l mem _ (List.mem_flatMap.mpr
      ⟨z,(List.mem_filter.mp orig).1,here⟩)).1 rfl
  have src (j) : (d.lane j).map Loc.point = source J G j := by rw [eq];exact (out.paths j).1
  have lanes (j) : ∃ jump, TaggedLane.Tagged phy (d.lane j) jump := by
    rw [eq]
    obtain ⟨jump,path⟩ := (out.paths j).2.1
    exact ⟨jump,path.move fun z mz => keep _ (away _ z mz)⟩
  obtain ⟨br,all,stored,cut⟩ := full src lanes
  have init := out.frame.fences
  exact ⟨br,all,(init 4 (by decide) (by decide)).trans all.ll.symm,
    (init 5 (by decide) (by decide)).trans all.lh.symm,
    (init 6 (by decide) (by decide)).trans all.rl.symm,
    (init 7 (by decide) (by decide)).trans all.rh.symm,phy,sub,off,stored,cut⟩

end DCH.Unified.Merger.DisjointCoreWindow
