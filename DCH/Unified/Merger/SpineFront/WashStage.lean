module
public import DCH.Unified.Merger.SpineFront.WashState
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
variable {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
open Crossing Sweep

def stage (flip : Bool) := Routine.seq (arg 19)
  (RegisterMap.program ((disconnect flip).toRoutine 0) extraPort)
  (.seq (arg 19) (fill.toRoutine (arg 19)) (RegisterMap.program (SpineFront.drain flip) extraPort))
def stageTime := 360 + 1 + (70 + 1 + drainTime)

structure StageLog (x : Data) (root : ℕ) (lo p hi : Loc) (flip : Bool) (tab : IncidentTable)
    (ws : Port → Word) (g k : Heap) (xs : List ℕ) : Prop where
  events : ∃ w y words row, Blanked g w (damageMask x p flip tab ws) ∧
    Log x tab p flip words work w y ∧
    RemovedSites x root row y k (outside (archives x) xs) (Crossing.slots.map ws) ∧
    ∀ i, Word.ptr i ∈ sitePorts.map words ↔ Want x lo p hi xs i

include post live ov change
set_option maxRecDepth 4096 in
theorem PostSlab.stage_run {m : FrontMem}
    (edit : PerturbedEdit I K b p xs J G flip)
    (snap : Snapshot x lo a.pivot hi root (extraState m).reg)
    (cache : (extraState m).reg 4 = .ptr a.pivot.cache)
    (sv : Saved (low (core (frontBase m))) h root l (ids rows) r)
    (sp : Split m.heap dst (owned ∪ f)) (sep : owned.Disjoint f) :
    ∃ t k, (stage flip).Runs m t stageTime m.size ∧ Split t.heap k (owned ∪ f) ∧
      (frontBase t).reg = (frontBase m).reg ∧
      StageLog x root lo a.pivot hi flip tab (extraState m).reg dst k (ids rows) := by
  have stock := post.archives_after change edit
  have paths : Routes x a.pivot flip tab dst := fun _ n ok => post.via change live ov edit n ok
  obtain ⟨u,w,first,sn,part,bl,ports,key⟩ := disconnect_runs live stock paths snap sp
  let v := RegisterMap.store extraPort m.reg u
  have call := RegisterMap.runs _ extraPort m.reg first
  unfold extraState at call
  rw [RegisterMap.store_gather] at call
  have eq : extraState v = u := RegisterMap.gather_store ..
  have kept : (frontBase v).reg = (frontBase m).reg := extra_preserves m u
  obtain ⟨z,mid,baseEq,hold,nil,loaded⟩ := fill_runs v
  have anchor : Snapshot x lo a.pivot hi root (extraState v).reg := eq.symm ▸ sn
  obtain ⟨next,more⟩ := preserve hold anchor
  have reg : Crossing.slots.map (extraState z).reg = Crossing.slots.map (extraState m).reg := by
    rw [more,eq,ports]
  have guard : (extraState z).reg 4 = .ptr a.pivot.cache := by
    rw [hold 4 (by tauto),eq,key,cache]
  have cut : Split (extraState z).heap w (owned ∪ f) := by
    change Split (frontBase z).heap _ _
    rw [baseEq];exact part
  have recorded : Extract.cells.map (low (core (frontBase v))).reg = words (ids rows) := by
    rw [←Extract.recorded sv.data]
    exact List.map_congr_left fun i _ => congrFun kept (main (Fin.castAdd 16 i))
  rw [recorded,eq,ports] at loaded
  obtain ⟨y,k,row,before,go,final,wash,log,cover⟩ := post.drain live next snap reg cut sep
    (stock_keep live bl stock) (post.wash_paths change live ov bl edit) nil guard loaded
  have last := RegisterMap.runs _ extraPort z.reg go
  unfold extraState at last
  rw [RegisterMap.store_gather] at last
  refine ⟨_,_,(Routine.seq_runs (arg 19) call (Routine.seq_runs (arg 19) mid last)).mono
    le_rfl (max_le le_rfl (max_le call.output_size (mid.output_size.trans call.output_size))),
    final,(extra_preserves z y).trans ?_,⟨_,_,_,_,bl,wash,log,cover⟩⟩
  rw [baseEq,kept]

end DCH.Unified.Merger.SpineFront
