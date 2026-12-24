module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSupplied
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutAudit
import Mathlib.Tactic

/-! The live masked graph gives physical guard cells and both cut list directions. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore SpineCore.Init Overlay
variable {J : Inputs} {G : Finset Point} {name : TieBookWrapper.Name} {tab : IncidentTable}
  {outer : Heap} {zz : SiteData}

open DisjointCoreFront SpineFront CutList Extract
namespace Supplied

theorem guard (a : Supplied J G name root x h) : GuardRows x h := by
  obtain ⟨base,outer,tab,live,ov⟩ := a.graph
  intro d c mc
  obtain ⟨l,r,br,q,rd,m₈,m₉⟩ := ov.endpoints d c mc
  have key (i) (m : i ∈ c.ids) : i ∈ cutKeys x :=
    List.mem_flatMap.mpr ⟨_,Cut.both mc,m⟩
  have point {v : Loc} (m : v.cache ∈ c.ids) (rd : outer.lookup v.cache = some (cutPointRow v.point)) :
      h.lookup v.cache = some (cutPointRow v.point) := by
    obtain ⟨_,lk,fields⟩ := ov.rows _ _ rd
    rw [lk]
    apply congrArg some
    funext j
    rcases fields j with e|⟨_,_,_,q,n,addr,_⟩
    · exact e
    have conflict (b : Bool) (mode : SpineCore.Phase)
        (hit : q ∈ (SpineCore.jobs x b mode).map mode.patch) : False := by
      obtain ⟨e,y,rfl⟩ := List.mem_map.mp hit
      cases mode with
      | lane =>
        obtain ⟨w,mw,rfl⟩ := List.mem_map.mp y
        change w.cache = v.cache at addr
        exact live.graph.cut_disjoint mc (inAll mw) (addr.symm ▸ m)
      | site =>
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp y
        have mb : z ∈ x.both := by cases b <;> simp [Data.both,mz]
        exact (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2 _
          (List.mem_append_right _ (key _ m)) _ (List.mem_flatMap.mpr ⟨z,mb,by
            cases e : z.owner <;> simp [Phase.patch,siteEntry,SiteData.ids,e]⟩) addr.symm
      | cut =>
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp y
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mz
        have rr := live.cut_keep (List.mem_flatMap.mpr ⟨_,Cut.both (List.getElem_mem hi),List.mem_cons_self⟩)
          ((live.graph.lanes b).cut _ hi).2.2
        change (x.cuts b)[i].addr = v.cache at addr
        rw [addr] at rr
        exact Cut.no_ptr (j:=0) (a:=(x.cuts b)[i].left.cache)
          (congrFun (Option.some.inj (rd.symm.trans rr)) 0)
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
    rcases n with n|n|n|n|n|n <;> exact (conflict _ _ n).elim
  obtain ⟨left,right⟩ := live.cut_points mc

  refine ⟨l,r,br,⟨point (by simp [Cut.ids]) left,point (by simp [Cut.ids]) right⟩,q,rd,?_,?_,m₈,m₉⟩ <;>
    obtain ⟨_,_,lk⟩ := (Retiring.graph_deck live.graph d).payload c mc <;>
    obtain ⟨_,read,eq⟩ := Retiring.old_fields live.view ov mc _ lk <;>
    cases Option.some.inj (rd.symm.trans read)
  · exact eq 0 (by unfold Retiring.body; decide)
  exact eq 1 (by unfold Retiring.body; decide)

theorem links (a : Supplied J G name root x h) (d) : Links h root d (x.cuts d) := by
  obtain ⟨base,outer,tab,live,ov⟩ := a.graph
  have deck := Retiring.graph_deck live.graph d
  refine ⟨deck.distinct,⟨_,a.top,by cases d <;> rfl⟩,deck.forward.move ?_,deck.backward.move ?_⟩
  · intro i mi q lk
    obtain ⟨_,mc,rfl⟩ := List.mem_map.mp mi
    obtain ⟨_,rd,fields⟩ := Retiring.old_fields live.view ov mc _ lk
    exact ⟨_,rd,fields 2 (by unfold Retiring.body; decide)⟩
  intro i mi q lk
  obtain ⟨_,mc,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mi)
  obtain ⟨_,rd,fields⟩ := Retiring.old_fields live.view ov mc _ lk
  exact ⟨_,rd,fields 7 (by unfold Retiring.body; decide)⟩

end Supplied

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
