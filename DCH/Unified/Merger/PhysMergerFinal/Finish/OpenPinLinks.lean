module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinBoard
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinDeliver
import Mathlib.Tactic

/-! The sweep needs both lane directions. Only the pin field can have changed in the preceding walk. -/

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

namespace OpenPin
open PinUndo PinCourse DisjointCoreBack.Hull GraphRows
open FingerTree24Mut (Step)

variable {x : Data} {h g k u f : Heap} {v : Loc} {vs : List Loc}
  {i : ℕ} {row : Row} {east : Bool} {m : Bank} {a b p : Word}


open DisjointCoreFront
variable {tab : IncidentTable} {d : Bool} {w : SpineBack.Window} {r : ℕ}

theorem lane_off (nd : x.bodyIds.Nodup) (mv : v ∈ x.all) : v.addr ∉ x.all.map Loc.cache := by
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  exact fun e => nd.1.1.1.2.2 _ (List.mem_map_of_mem mv) _ e rfl

theorem links (raw : Raw x r tab h) (parts : Pieces x (GraphRows.body x (canonical x h)))
    (c : Circuit x h w) (ord : Interval x w) (mask : Repair.SafeMask x w h)
    (p : PinsOnly x h g) (d : Bool) : PinUndo.Links x d g := by
  have nd := raw.unique_body
  have sub : w.sites.full ⊆ x.both := by rw [←ord.order]; exact (spine_scan x).sub
  have src := raw.canonical
  have read := physical (h:=canonical x h) (w:=w) (by rwa [ord.clean]) (by rwa [ord.clean])
    (by rw [ord.clean]; exact (c.restore sub nd).cut) d
  have keep {i : ℕ} {j : Fin 10} {q : Word} (a : Field (canonical x h) i j q)
      (ne : j ≠ 7) (ne' : j ≠ 8) : Field g i j q := by
    obtain ⟨_,old,eq⟩ := a
    have actual := (GraphRows.packed x h).read old
    obtain ⟨s,rd,_⟩ := p.retain actual
    obtain ⟨_,prev,value⟩ := p.same i s rd
    cases Option.some.inj (prev.symm.trans actual)
    exact ⟨_,rd,(value _ ne').symm.trans ((compress_other ne).trans eq)⟩
  have cut := (c.move ord nd p).cut
  refine ⟨⟨read.toSortedLane,read.addresses,fun _ mv => keep (read.cache _ mv)
    (by decide) (by decide),?_,?_⟩,?_,?_⟩
  · intro pre v tail eq
    have mv : v ∈ x.lane d := by simp [eq]
    obtain ⟨l,b,e⟩ := read.loc _ _ _ eq
    refine ⟨keep l (by decide) (by decide),keep b (by decide) (by decide),?_⟩
    by_cases hit : masked x h v.addr
    · obtain ⟨s,lk,tag⟩ := hit.2
      exact .inr ⟨⟨_,(p.off _ (lane_off nd (inAll mv))).trans lk,tag⟩,mask.shelter d _ mv hit⟩
    rcases e with ⟨s,lk,tag⟩ | ⟨⟨s,lk,tag⟩,m⟩
    · have rd := (GraphRows.packed x h).read lk
      rw [compress_keep hit] at rd
      exact .inl ⟨_,(p.off _ (lane_off nd (inAll mv))).trans rd,tag⟩
    have rd := (GraphRows.packed x h).read lk
    rw [compress_keep hit] at rd
    exact .inr ⟨⟨_,(p.off _ (lane_off nd (inAll mv))).trans rd,tag⟩,m⟩
  · intro y my
    obtain ⟨a,b,br,_,lk,_,exit⟩ := cut d _ my
    exact ⟨_,_,br,_,lk,exit⟩
  · intro y my
    obtain ⟨a,b,br,_,lk,entry,_⟩ := cut d _ my
    exact ⟨_,_,br,_,lk,entry⟩
  intro pre v tail eq
  have lt : pre.length < (x.lane d).length := by simp [eq]
  have e : (x.lane d)[pre.length] = v := by simp [eq]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (parts.lanes d).cells _ lt
  rw [e] at lk
  have mv : v ∈ x.all := inAll (b:=d) (by simp [eq])
  obtain ⟨row,rd,_⟩ := src.pointer _ mv
  have hit : v.addr ∈ x.all.map Loc.addr := List.mem_map_of_mem mv
  have mem : v.addr ∈ x.bodyIds := by
    simp only [Data.bodyIds,Data.ids,List.tail_cons,List.mem_append];tauto
  rw [GraphRows.body,mapped_read _ mem rd,GraphRows.stripped,ite_eq_left hit,
    rewind_off (address_off nd mv)] at lk
  have three : row 3 = prev ((x.lane d).map Loc.addr) pre.length :=
    congrFun (Option.some.inj lk) 3
  apply keep _ (by decide) (by decide)
  refine ⟨_,rd,three.trans ?_⟩
  rw [prev,eq,←List.map_take,List.take_left]
  simp [Ends.first,front]

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
