module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLanes
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Surviving
import Mathlib.Tactic

/-! Every physical bypass left by disconnection comes from a surviving bridge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Crossing
variable {final done_ : Heap} {ws : Port → Word}
  (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)

open Start.Bridge MergerBands
open PointerBridgeSearch TaggedBridgeSearch
open SpineFront.Lineage
variable {o : OwnerRec} {dir : Bool} {data : Data} {A B : Inputs} {q : Point}

theorem retain (model : Forecast x y I J K G b false a lo hi pkt vs)
    (m : v ∈ x.lane d) (off : v ≠ a.pivot) : v ∈ y.lane d := by
  by_cases e : d = b
  · subst d
    obtain ⟨pre,tail,old,now⟩ := model.span
    simp [old,off] at m
    simp [now];tauto
  have eq : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [eq,model.other,←eq]
  exact m

theorem clear_contact (m : o ∈ DisjointCoreFront.owners x) (safe : o ∉ damageOwners x lo a.pivot hi)
    (dir : Bool) : o.dst dir ≠ a.pivot := by
  intro h
  have hit : o ∈ byContact x a.pivot dir :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,h⟩
  apply safe
  apply Finset.mem_union_left
  cases dir
  · exact Finset.mem_union_left _ hit
  exact Finset.mem_union_right _ hit


include w
theorem Linked.safe (mask : Compressed y (laneHeap a (tab a.pivot) h patch lo hi e) final)
    (snap : Snapshot x lo a.pivot hi root ws)
    (bl : Blanked final done_ (damageMask x a.pivot false tab ws)) (mv : v ∈ y.lane d) :
    Safe x lo a.pivot hi d done_ v := by
  obtain ⟨_,_,live,_⟩ := w.graph
  have reduce : Reduced (damageMask x a.pivot false tab ws)
      (laneHeap a (tab a.pivot) h patch lo hi e) done_ (y.lane d) := by
    intro v mv p q u w' rd
    obtain ⟨off,idx⟩ := w.node (w.source mv)
    apply reduced_node bl ((mask.keep off).trans rd) rfl
    intro j hit
    obtain ⟨_,mz,⟨_,ok⟩|⟨eq,_⟩⟩ := reaches live.graph hit
    · exact ok
    exact (idx _ mz eq).elim
  obtain ⟨_,_,span,_⟩ := w.model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  have view : ViewJoined h (stripped a (tab a.pivot) h) patch (remaining x a.pivot) vs
      lo hi e (fun _ => False) := by
    have o := w.join
    refine ⟨⟨?_,o.old.nodes,o.old.apart⟩,o.patch,o.path,o.sep,o.dis,o.left,o.right,o.ends⟩
    intro u mu
    obtain ⟨stored,idx,ok,apart⟩ := o.old.stored _ mu
    exact ⟨stored,idx,.of ok,apart⟩
  rcases w.parts mv with ⟨old,ne⟩ | ⟨_,n⟩
  · exact surviving view reduce w.inside.layout.logical (w.oldTagged d) snap live.graph
      (inAll mp) mv old ne
  exact new_point view reduce mv n

omit w in
theorem bypass_owner (model : Forecast x data I J K G b false a lo hi pkt vs)
    (tag : Tagged done_ (data.lane d) (data.jump d))
    (safe : ∀ v ∈ data.lane d, Safe x lo a.pivot hi d done_ v)
    (hi' : i < (data.lane d).length) (hj : j < (data.lane d).length)
    (arc : data.jump d i dir = some j) :
    ∃ o ∈ DisjointCoreFront.owners x, o ∉ damageOwners x lo a.pivot hi ∧
      (data.lane d)[i] = o.src dir ∧ (data.lane d)[j] = o.dst dir ∧
      o.dst dir ∈ x.lane d := by
  have valid := safe _ (List.getElem_mem hi')
  have lt : i < (path data d).length := by simpa [path_length,DisjointCoreFront.nodes] using hi'
  have lk := tag.nodeRow i lt
  change done_.lookup (addr data d i) = _ at lk
  rw [show addr data d i = _ from at_node hi'] at lk
  have key : linkWord (addr data d) (data.jump d i dir) = .ptr (data.lane d)[j].node := by
    rw [arc,linkWord,show addr data d j = _ from at_node hj]
  obtain ⟨o,m,off,old,dst,live,_⟩ := valid _ lk dir (data.lane d)[j].node (by cases dir <;> exact key)
  have after_ := retain model live (clear_contact m off dir)
  exact ⟨o,m,off,old,List.inj_on_of_nodup_map tag.nd (List.getElem_mem hj) after_ dst,live⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
