module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseGraph
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseOnSpine
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinMask
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

open SpineCore.Init Overlay Extract
variable {J A : Inputs} {K : Finset Point} {name : Name} {τ : Params}
  {C D : SpineCore.Columns}

theorem AdjacentRun.Processed.site_line
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (ov : SpineOverlay x placedHeap h) (nd : (x.ids root).Nodup) (sub : us ⊆ x.lane d) :
    Extract.line (repinned job us g) (Extract.addresses dst) := by
  have eq : Extract.addresses dst = Extract.addresses x := by
    rw [Extract.addresses,Extract.addresses,a.spine,List.map_map];rfl
  rw [eq]
  have keep {i r} (m : i ∈ Extract.addresses x) (lk : h.lookup i = some r) :
      (repinned job us g).lookup i = some r := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact p.siteSame nd sub (Pin.site_mem mz) lk
  exact ⟨(Extract.read_line ov).1.move (fun _ m _ lk => ⟨_,keep m lk,rfl⟩),
    (Extract.read_line ov).2.move (fun _ m _ lk => ⟨_,keep (List.mem_reverse.mp m) lk,rfl⟩)⟩

theorem AdjacentRun.Processed.ends
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (sub : us ⊆ x.lane d) : CutEndpoints dst (repinned job us g) := by
  intro b c mc
  obtain ⟨v,w,br,_,q,rd,_,_,lo,hi⟩ := p.state.guards b c mc
  have inc : us.map Loc.cache ⊆ dst.all.map Loc.cache := by
    rw [a.all,List.map_map]
    exact List.map_subset Loc.cache (subAll sub)
  have off : c.addr ∉ (anchors us).map Loc.cache := fun n =>
    cut_not_cache p.state.unique mc List.mem_cons_self (inc (List.map_subset _ anchors_subset n))
  exact ⟨_,_,br,_,(putPins_off off).trans rd,lo,hi⟩

def complete_window (x : Data) : SpineBack.Window :=
  ⟨⟨[],spine x,[]⟩,fun _ => ⟨[],[],[]⟩,fun _ => [],fun _ => [],fun _ => [],
    fun _ => .nil,fun _ => .nil,fun _ => List.nil_subset _⟩

theorem line_mask (raw : Raw x root tab h) (order : Axis.Shape τ A x C)
    (walk : Extract.line h (Extract.addresses x)) (ends : CutEndpoints x h)
    (owners : OwnerLinks τ A x h C) (cache : Pin.Caches x h) :
    Mask (GraphRows.placed x root tab h) h (schedule x) := by
  have ports : PinCourse.Ports x h (complete_window x) := by
    refine ⟨?_,⟨trivial,trivial⟩,walk,?_,ends,cache⟩
    · intro z mz none
      obtain ⟨b,mem⟩ : ∃ b, z ∈ x.archive b :=
        (List.mem_append.mp mz).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
      have plain : z ∈ History.plain x b :=
        List.mem_filter.mpr ⟨Data.mem_serial.mpr mem,by simp [none]⟩
      rw [←order.streams] at plain
      exact .inr (List.mem_map_of_mem (List.mem_filter.mp plain).1)
    intro o mo q lk
    obtain ⟨z,mz,e⟩ := List.mem_filterMap.mp mo
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rd,l,r⟩ := owners _ mz _ e
    cases Option.some.inj (rd.symm.trans lk)
    have ptr (k : Option ℕ) : PinCourse.Pointer (optPtr k) := by
      cases k
      · exact .inl rfl
      exact .inr ⟨_,rfl⟩
    rw [l,r]
    exact ⟨ptr _,ptr _⟩
  exact raw.unmask fun _ _ lk _ m => ports.local raw lk m

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
