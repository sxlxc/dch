module

public import DCH.Merger.Machine.ScanPivotJoinCache
import Mathlib.Tactic

/-! For an actual splice, every retained interval with unchanged keys keeps exactly its source addresses. This applies when lengths before the interval change, and preserves cached probe pointers without an offset adjustment. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open BridgeCode.Capture

variable {V T : Finset Point} {old : CandidateTable V} {next : CandidateTable T}
  {before after_ : List Cell} {root : ℕ} {m : BridgeCode.Mem} {lo p hi : Point} {L : List Point}
  {s : Slice (SiteInput V)} {t : Slice (SiteInput T)}

def portion (cs : List Cell) (s : Slice (SiteInput V)) :=
  (cs.drop s.first).take s.size

private theorem within {c : Cell} (h : c∈portion before s) : c∈before :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem points (aligned : before.map Cell.point=UpperChain V) (base : s.data=old.data) :
    (portion before s).map Cell.point=s.items.map SiteInput.p := by
  have items : (s.data.toList.drop s.first).take s.size=s.items := by
    apply List.ext_getElem
    · have := s.bound
      simp [Slice.size]
      omega
    · intro i h lt
      rw [List.getElem_take,List.getElem_drop,s.atIndex i (by simpa using lt)]
      rfl
  rw [portion,List.map_take,List.map_drop,aligned,←old.points,←base,
    ←List.map_drop,←List.map_take,items]

private theorem nodup (aligned : before.map Cell.point=UpperChain V) :
    (before.map Cell.point).Nodup := by
  rw [aligned]
  exact (upperChain_increasing V).imp fun h e => h.ne (congrArg Prod.fst e)

theorem stable (edit : CandidateRead.Stored old next before after_ root m lo p hi L)
    (aligned : before.map Cell.point=UpperChain V) (now : after_.map Cell.point=UpperChain T)
    (base : s.data=old.data) (base' : t.data=next.data)
    (keys : s.items.map SiteInput.p=t.items.map SiteInput.p) (omit_ : p∉s.items.map SiteInput.p) :
    segmentOf (before.map Cell.addr) s=segmentOf (after_.map Cell.addr) t := by
  have src := points aligned base
  have dst := points now base'
  have keep : portion before s ⊆ after_ := by
    obtain ⟨pre,tail,fresh,a,z,b,_,prior,later,_,_,rfl,_⟩ := edit
    intro c h
    have other : c≠z := by
      intro eq
      exact omit_ (src ▸ (List.mem_map.mpr ⟨c,h,congrArg Cell.point eq⟩))
    have old_ := within h
    rw [prior] at old_
    rw [later]
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at old_ ⊢
    tauto
  have eq := src.trans (keys.trans dst.symm)
  have same : portion before s=portion after_ t := by
    apply List.ext_getElem
    · simpa using congrArg List.length eq
    · intro i h g
      have point := congrArg (fun xs => xs[i]?) eq
      simp only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_eq_getElem g,
        Option.map_some,Option.some.injEq] at point
      exact List.inj_on_of_nodup_map (nodup now) (keep (List.getElem_mem h)) (within (List.getElem_mem g)) point
  rw [segmentOf,segmentOf,←List.map_drop,←List.map_take,←List.map_drop,←List.map_take]
  exact congrArg (List.map Cell.addr) same

end DCH.Merger.Physical.PaperReplace.Direct.Junction
