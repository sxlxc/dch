module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBracket
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedCommit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphPlacement
import Mathlib.Tactic

/-! Recover the actual cache-clearing walk and the clipped track from physical lane rows. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinCourse
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}


open GraphRows DisjointCoreBack.Hull
variable {tab : IncidentTable} {w : SpineBack.Window} {i : ℕ} {j : Fin 10} {q : Word}

theorem restore (lk : Field (Wipe.wipe h vs) i j q) (ne : j ≠ 8) : Field h i j q := by
  induction vs generalizing h with
  | nil => exact lk
  | cons l ls ih => exact IndexedHull.before_poke (ih lk) ne

theorem physical (raw : Raw x r tab (w.clean h)) (parts : Pieces x (body x (w.clean h)))
    (ends : CutEndpoints x (w.clean h)) (d) : Physical x d h := by
  have nd := raw.unique_body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have both := nd.1.1.1.1
  rw [Data.all,List.map_append,List.nodup_append] at both
  have names : ((x.lane d).map Loc.addr).Nodup := by
    cases d
    · exact both.1
    exact both.2.1
  have side : ∀ v ∈ x.lane d, v.side = d := by
    intro v n
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp n
    exact ((parts.lanes d).cells i h).1
  have markers : SortedLane x d := by
    refine ⟨names.of_map _,side,?_,?_⟩
    · intro v mv i eq
      have m := parts.shortcut _ (inAll mv) _ eq
      rwa [side _ mv] at m
    intro c mc
    obtain ⟨_,_,br,_⟩ := ends _ _ mc
    exact ⟨_,_,br⟩
  refine ⟨markers,names,?_,?_,?_⟩
  · intro v mv
    obtain ⟨row,lk,e⟩ := raw.cache v (inAll mv)
    have six : row 6 = .ptr v.addr := by
      have q := congrFun e 6
      change (if port x v.cache 6 then Word.nil else row 6) = Word.ptr v.addr at q
      split at q
      · contradiction
      exact q
    exact restore ⟨_,lk,six⟩ (by decide)
  · intro pre v raw_ cut
    have lt : pre.length < (x.lane d).length := by simp [cut]
    have eq : (x.lane d)[pre.length] = v := by simp [cut]
    obtain ⟨_,_,_,_,_,_,lk⟩ := (parts.lanes d).cells _ lt
    rw [eq] at lk
    have mv : v ∈ x.all := inAll (b:=d) (by simp [cut])
    obtain ⟨row,read,_⟩ := raw.pointer _ mv
    have hit : v.addr ∈ x.all.map Loc.addr := List.mem_map_of_mem mv
    have mem : v.addr ∈ x.bodyIds := by
      simp only [Data.bodyIds,Data.ids,List.tail_cons,List.mem_append];tauto
    rw [GraphRows.body,mapped_read _ mem read,GraphRows.stripped,ite_eq_left hit,
      rewind_off (address_off raw.unique_body mv)] at lk
    have one : row 1 = next ((x.lane d).map Loc.addr) pre.length :=
      congrFun (Option.some.inj lk) 1
    have two : row 2 = .ptr v.cache := congrFun (Option.some.inj lk) 2
    have seven : row 7 = optPtr v.shortcut := congrFun (Option.some.inj lk) 7
    have nxt : next ((x.lane d).map Loc.addr) pre.length = Ends.first raw_ := by
      rw [next,cut,List.map_append,List.getElem?_append_right (by simp)]
      simp [Ends.first,front,List.head?_eq_getElem?]
    exact ⟨restore ⟨_,read,one.trans nxt⟩ (by decide),restore ⟨_,read,two⟩ (by decide),
      .inl (restore ⟨_,read,seven⟩ (by decide))⟩
  intro c mc
  obtain ⟨_,_,br,_,read,_,out⟩ := ends _ _ mc
  exact ⟨_,_,br,restore ⟨_,read,out⟩ (by decide)⟩

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
