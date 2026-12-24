module

public import DCH.Merger.Machine.ScanPivotDynamicPacket
import Mathlib.Tactic

/-! Use the strict source order to identify each reused exterior address in the post-splice window. The equality is a representation proof. The machine only runs Gather on the packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic BridgeCode.Capture
variable {V T : Finset Point} {old : CandidateTable V} {next : CandidateTable T}
  {before after_ : List Cell} {root : ℕ} {m : Mem} {lo p hi : Point} {L : List Point}
  {l r : Slice (SiteInput V)} {whole : Slice (SiteInput T)}

def key (c : Cell) := c.point.1

theorem portion_points (aligned : before.map Cell.point=UpperChain V) (base : l.data=old.data) :
    (portion before l).map Cell.point=l.items.map SiteInput.p := by
  have items_ : (l.data.toList.drop l.first).take l.size=l.items := by
    apply List.ext_getElem
    · have := l.bound
      simp [Slice.size]
      omega
    · intro i h lt
      rw [List.getElem_take,List.getElem_drop,l.atIndex i (by simpa using lt)]
      rfl
  rw [portion,List.map_take,List.map_drop,aligned,←old.points,←base,
    ←List.map_drop,←List.map_take,items_]

theorem portion_ids (before : List Cell) (l : Slice (SiteInput V)) :
    segmentOf (before.map Cell.addr) l=(portion before l).map Cell.addr := by
  rw [segmentOf,portion,List.map_take,List.map_drop]

theorem portion_within (before : List Cell) (l : Slice (SiteInput V)) : portion before l⊆before :=
  fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem keys_same {a b : List Cell} (aligned : after_.map Cell.point=UpperChain T)
    (one : a⊆after_) (two : b⊆after_) (keys : a.map key=b.map key) : a=b := by
  have clear : (after_.map key).Nodup := by
    change (after_.map (Prod.fst ∘ Cell.point)).Nodup
    rw [←List.map_map,aligned]
    exact (List.pairwise_map.mpr (upperChain_increasing T)).imp (fun lt => ne_of_lt lt)
  apply List.ext_getElem
  · simpa using congrArg List.length keys
  · intro i h g
    have point := congrArg (fun xs => xs[i]?) keys
    simp only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_eq_getElem g,
      Option.map_some,Option.some.injEq] at point
    exact List.inj_on_of_nodup_map clear (one (List.getElem_mem h)) (two (List.getElem_mem g)) point

theorem aligned (edit : CandidateRead.Stored old next before after_ root m lo p hi L)
    (prior : before.map Cell.point=UpperChain V) (later : after_.map Cell.point=UpperChain T)
    (left : l.data=old.data) (right : r.data=old.data) (full : whole.data=next.data)
    (l_: p∉l.items.map SiteInput.p) (r_: p∉r.items.map SiteInput.p)
    (order : l.items.map (fun x => x.p.1)++L.map Prod.fst++r.items.map (fun x => x.p.1)=
      whole.items.map (fun x => x.p.1)) :
    ∃ys,Packet m ys (2*L.length+1) ∧ ys.length=L.length ∧
      (segmentOf (before.map Cell.addr) l).map Ptr.cell++ys++
      (segmentOf (before.map Cell.addr) r).map Ptr.cell=
        (segmentOf (after_.map Cell.addr) whole).map Ptr.cell := by
  obtain ⟨pre,tail,fresh,a,z,b,out,was,now,packet,_,gone,_,thread,lp,rp,_⟩ := edit
  have go := gather_packet (now ▸ thread : Thread m.heap root (pre++(a::fresh)++b::tail)) lp rp
  have len : fresh.length=L.length := by rw [←packet,List.length_map]
  rw [len] at go
  have front := portion_points prior left
  have back := portion_points prior right
  have final_ := portion_points later full
  have keep (s : Slice (SiteInput V)) (eq : (portion before s).map Cell.point=s.items.map SiteInput.p)
      (skip_ : p∉s.items.map SiteInput.p) : portion before s ⊆ after_ := by
    intro c h
    have other : c≠z := by
      intro e
      apply skip_
      rw [←eq]
      exact List.mem_map.mpr ⟨c,h,(congrArg Cell.point e).trans gone⟩
    have mem := portion_within before s h
    rw [was] at mem
    rw [now]
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    tauto
  have kept : portion before l++fresh++portion before r ⊆ after_ := by
    intro c mem
    rcases List.mem_append.mp mem with mid|end_
    · rcases List.mem_append.mp mid with first_|new_
      · exact keep l front l_ first_
      · rw [now]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ new_))
    · exact keep r back r_ end_
  have same : portion before l++fresh++portion before r=portion after_ whole := by
    apply keys_same later kept (portion_within _ _)
    change List.map (Prod.fst ∘ Cell.point) _=List.map (Prod.fst ∘ Cell.point) _
    rw [←List.map_map,←List.map_map,List.map_append,List.map_append,List.map_append,front,back,packet,final_]
    simp only [List.map_append,List.map_map,Function.comp_def]
    exact order
  refine ⟨_,go,by rw [List.length_map,List.length_map,len],?_⟩
  simp only [portion_ids,←same,List.map_append]

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
