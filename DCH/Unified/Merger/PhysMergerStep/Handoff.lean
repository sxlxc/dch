module
public import DCH.Unified.Merger.PhysMergerStep.Sources
public import DCH.Unified.Merger.PhysMergerStep.Account
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Opening SideQueue CutList RetireQueue SearchBounds
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

structure ScanFrame (t : Mem) (data : Data) (ys : List SiteData) (f : Heap)
    (J : Inputs) (G : Finset Point) (reserve : ℕ) : Prop where
  split : ∃ (d : WindowData) (core : Heap), d.lane = data.lane ∧ d.exteriorSites = data.archive ∧
    d.windowSites = ys ∧ Waiting (phaseView t) d J G reserve ∧
    Split t.heap core (d.directory ∪ f) ∧ d.directory.Disjoint f ∧
    (∀ i ∈ ys.flatMap SiteData.ids, i ∈ core) ∧
    ArchivePath.Chains core (fun j => (data.archive j).map SiteData.addr) ∧
    ∃ br : SearchBracket d, Full br ∧
      saved (phaseView t) (Emit.source 4) = br.westWindow.loPtr ∧
      saved (phaseView t) (Emit.source 5) = br.westWindow.hiPtr ∧
      saved (phaseView t) (Emit.source 6) = br.eastWindow.loPtr ∧
      saved (phaseView t) (Emit.source 7) = br.eastWindow.hiPtr ∧
      ∃ phy, CertRefine.Seed.Contains phy t.heap ∧
        (∀ i ∈ phy, i ∉ ys.flatMap SiteData.ids) ∧ br.Stored phy ∧ br.fence.cut phy = phy
  blank : ∀ i : Fin 10, i.val ≤ 3 → saved (phaseView t) (Emit.source i) = .nil
  trees : ∀ z ∈ ys,
    (∃ c, SplitterFast.fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage) ∨
    ∃ p q n, FingerTree24SplitJoin.Rep z.handle p q z.entries n z.storage ∧
      z.splitterPhi = SplitterFast.fastSplitter.openPhi z.entries n

theorem scan_frame (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone) :
    ScanFrame t data ys f J G (x.reserve - archiveReserve (side zs b) + surcharge m) := by
  obtain ⟨d,lanes,ext,_,sp,wait,k,part,sep,inside,chains⟩ := out.handoff
  rw [sp.reserve] at wait
  rw [ext] at chains
  refine ⟨⟨{d with windowSites := ys},k,lanes,ext,rfl,wait,part,sep,inside,chains,
    out.search lanes⟩,?_,?_⟩
  · intro i le
    rcases le.eq_or_lt with eq|lt
    · rw [show i = 3 from Fin.ext eq]
      exact wait.events_nil
    exact wait.emit_blank i lt
  intro z hz
  obtain ⟨_,_,_,l,r,_,_,_,_,tree⟩ := (out.site hz).tree
  split at tree
  · exact .inl tree
  exact .inr ⟨l,r,tree⟩

def ReleaseAudit {b : Bool} (q s t : Mem) (retired : List SiteData) (gone : Finset ℕ) :=
  let dead := (retired.flatMap SiteData.ids).toFinset
  t.heap.keys = q.heap.keys \ (dead ∪ gone) ∧ Disjoint dead gone ∧
  (∃ mid, s.heap = mid.heap ∧ ReleasesAll (RetireQueue.stage b) q mid
    (fixedCost + archiveReserve retired + 39) q.size dead) ∧
  ReleasesAll openWindowRoutine s t 2673 s.size gone

theorem scan_releases (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone) :
    ReleaseAudit (b:=b) q s t (side zs b) gone := by
  obtain ⟨exact_,sep,_,one,two⟩ := out.releases
  exact ⟨exact_,sep,one,two⟩

end DCH.Unified.Merger.PhysMergerStep
