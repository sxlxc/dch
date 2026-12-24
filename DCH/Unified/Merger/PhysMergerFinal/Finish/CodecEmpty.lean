module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecTemporary
import Mathlib.Tactic

/-! Since all permanent bypass fields were empty before replacement, they are still empty when capture is activated. -/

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

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

variable {win : Hull.Window} {ll rr : Option Refit}

open TieBookWrapper (values delivered)
variable {u' : Name} {edgeList : List Hull.Edge}

open TwoPhaseEngine
variable {q : Heap}

variable {patched : Heap} {jump : Bypasses}

variable {s t : FrontMem} {old : Data}
  (stage : Unhooked root I J K G u b p pkt h g f s t x old a lo hi tab patch vs e done_)
  (same : y.lane = old.lane)
  (w : Prepared root I J K G u b p pkt h g x y a lo hi vs done_)

open PointerBridgeSearch TaggedBridgeSearch
def EmptyIndex (y : Data) : Prop := ∀ d i dir, y.jump d i dir = none

theorem Guard.unique (a : Guard y done_ J G) : (y.all.map Loc.node).Nodup := by
  rw [Data.all,List.map_append]
  refine List.nodup_append.mpr ⟨(a.1 false).nd,(a.1 true).nd,?_⟩
  intro i mi j mj eq
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mi
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mj
  obtain ⟨_,rd,e⟩ := node_live (a.1 false) mv
  obtain ⟨_,lk,g⟩ := node_live (a.1 true) mu
  rw [eq] at rd
  cases Option.some.inj (rd.symm.trans lk)
  have same := Word.ptr.inj (e.symm.trans g)
  obtain ⟨_,rd,p⟩ := a.2.1 _ v mv
  obtain ⟨_,lk,q⟩ := a.2.1 _ u mu
  rw [same] at rd
  cases Option.some.inj (rd.symm.trans lk)
  have bit := p.symm.trans q
  simp [TieBookWrapper.bit] at bit

include stage
theorem Unhooked.unjumped (nil : EmptyIndex x) :
    ∃ data, data.lane = old.lane ∧ data.cuts = old.cuts ∧
      Prepared root I J K G u b p pkt h g x data a lo hi vs done_ ∧ EmptyIndex data := by
  obtain ⟨y,same,cuts,w⟩ := stage.ready
  obtain ⟨_,_,⟨_,snap,_,_,_,link⟩,_,mask,blank,_⟩ := stage.prior
  let j : Bypasses := fun _ _ _ => none
  have rows (d) : Tagged done_ (y.lane d) (j d) := by
    have tag := w.guard.1 d
    refine ⟨⟨tag.injective,tag.prev_eq,tag.next_eq,fun _ _ _ _ hit => by cases hit⟩,?_⟩
    intro i hi
    have lt : i < (y.lane d).length := by
      simpa [SymChain.length,MergerReplace.Search.model] using hi
    have clear (dir) : y.jump d i dir = none := by
      by_contra ne
      obtain ⟨k,hit⟩ := Option.ne_none_iff_exists'.mp ne
      have lk := tag.nodeRow _ hi
      change done_.lookup (DisjointCoreFront.addr y d i) = _ at lk
      rw [show DisjointCoreFront.addr y d i = _ from at_node lt] at lk
      have mv : (y.lane d)[i] ∈ old.lane d := by rw [←same]; exact List.getElem_mem lt
      have safe := link.safe mask snap blank mv
      have key : linkWord (DisjointCoreFront.addr y d) (y.jump d i dir) =
          .ptr (DisjointCoreFront.addr y d k) := by rw [hit];rfl
      have origin := safe _ lk dir (DisjointCoreFront.addr y d k) (by cases dir <;> exact key)
      obtain ⟨_,_,_,_,_,_,n,p,ptr⟩ := origin
      rw [nil] at ptr;contradiction
    rw [tag.nodeRow _ hi]
    simp [taggedRow,ptrRow,clear,j]
  refine ⟨temp y j,same,cuts,stage.patch_ready same w (fun _ _ _ hit => hit) rows ?_,
    fun _ _ _ => rfl⟩
  exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ hit => by cases hit

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
