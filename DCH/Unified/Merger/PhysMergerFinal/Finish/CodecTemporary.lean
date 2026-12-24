module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPatchRows
import Mathlib.Tactic

/-! Adapt a temporary bypass index to the protected search and return the same geometric contacts after restoring it. -/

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

def temp (y : Data) (jump : Bypasses) := { y with jump := jump }

include stage same w
theorem Unhooked.archiveOff (m : i = root ∨ i ∈ x.both.flatMap SiteData.ids) :
    DisjointCoreBack.Away y i := by
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_⟩ := stage.prior
  obtain ⟨base,_,_,live,ov⟩ := w.inside.layout.physical
  intro d hit
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
  rw [same] at mv
  rcases link.source mv with prior|fresh
  · have off := SpineFront.archiveOff.old live.graph
      (List.mem_append_left _ (node_key (mem_remaining.mp prior).1))
    exact m.elim off.1 off.2
  have mem : v.node ∈ base.keys := by
    rw [live.graph.cover,List.mem_toFinset]
    exact List.mem_cons.mpr (m.imp_right (List.mem_append_right _))
  apply link.fresh.1 _ (link.join.path.mem fresh)
  rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
  exact live.placed.old (Finmap.mem_keys.mp mem)

theorem Unhooked.patch_ready (rest : Rest y done_ patched)
    (tag : ∀ d, Tagged patched (y.lane d) (jump d))
    (safe : ∀ᶠ τ in levels, Protected (temp y jump) τ (painted τ J G)) :
    Prepared root I J K G u b p pkt h g x (temp y jump) a lo hi vs patched := by
  obtain ⟨_,_,_,live,_⟩ := w.inside.layout.physical
  have model : Forecast x (temp y jump) I J K G b false a lo hi pkt vs := by
    refine ⟨w.model.span,w.model.other,w.model.src,w.model.cuts,w.model.retained,?_⟩
    filter_upwards [w.model.exact] with τ e
    intro d
    obtain ⟨geom,eq,own⟩ := e d
    exact ⟨⟨geom.valid,geom.exactFamily,geom.active,geom.apart,geom.owners,geom.region,
      geom.shrink⟩,eq,own⟩
  obtain ⟨q,mask,rows,tag'⟩ := w.logical
  obtain ⟨q',new,carry⟩ := logical_patch w.guard mask rows rest
  refine ⟨w.inside,model,⟨tag,?_,?_⟩,w.archive.move live.graph ?_,q',new,
    patch_rows (y:=y) w.guard tag' rows carry,?_⟩
  · intro d v mv
    obtain ⟨_,lk,mark⟩ := w.guard.2.1 d v mv
    exact ⟨_,rest _ (w.guard.off mv) _ lk,mark⟩
  · exact (w.guard.2.2.and safe).mono fun _ ok => ⟨ok.1.1,ok.2⟩
  · intro i m row rd
    exact ⟨_,rest _ (stage.archiveOff same w m) _ rd,rfl,rfl,fun _ => rfl⟩
  intro d
  apply (tag d).move
  intro v mv
  have off : ¬ Deep y v.node := by
    intro hit
    obtain ⟨u,mu,eq,_⟩ := hit.loc
    obtain ⟨d',n⟩ : ∃ d', u ∈ y.lane d' :=
      (List.mem_append.mp mu).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
    exact w.guard.off n d (List.mem_map.mpr ⟨v,mv,eq.symm⟩)
  exact (new.keep off).symm
omit stage same w

theorem Saved.restore {reg : Fin WSlate → Word}
    (old : Saved x (temp y jump) J G v d reg k) : Saved x y J G v d reg k := by
  rcases old with none|⟨o,ptr,one,⟨l,r,src,dst,item,answer,q,now,hit,found,left,right,cost,_⟩⟩
  · exact .inl none
  obtain ⟨spec,hl,hr⟩ := hit.spec
  refine .inr ⟨o,ptr,one,⟨l,r,src,dst,item,answer,q,⟨now.left,now.right⟩,
    ⟨hit.left,hit.right,hit.geometry,⟨spec.left,spec.right,spec.west,spec.east,
      spec.pair,spec.ports,spec.members⟩,hl,hr⟩,⟨found.starts,found.sep,?_,found.sound,
        found.left,found.right⟩,left,right,cost,trivial⟩⟩
  filter_upwards [found.located] with τ pos
  obtain ⟨d,l,r,a,c,place,other⟩ := pos
  exact ⟨d,l,r,a,c,⟨place.left,place.right⟩,other⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
