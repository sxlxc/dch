module
public import DCH.Unified.Merger.DisjointCore.HitAppend
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Hits
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

open Placement

def side (high : Bool) : Micro := .seqList [
  .read 0 (if high then 3 else 2) 1,.read 1 0 2,.const 2 3,
  .ifEq 2 3 (.seqList [.read 1 2 5,.read 5 3 6,.ifEq 6 8 .skip insertHit]) .skip]

variable {z : SiteData} {p q : Word} {a : Buffer}

theorem side_runs (high : Bool) (graph : Graph x root h) (seed : Seed x)
    (place : Placement h g x.all.toFinset (table x tab a))
    (sp : Split s.heap g f) (m : z ∈ x.both) (rd : h.lookup z.addr = some (siteRow z p q))
    (cur : s.reg 0 = .ptr z.addr) (nil : s.reg 8 = .nil)
    (cap : ∀ v ∈ x.all, (push a z high v).length ≤ 4) :
    ∃ t k, ((side high).toRoutine 8).Runs s t 40 s.size ∧ Split t.heap k f ∧
      Placement h k x.all.toFinset (table x tab (push a z high)) ∧ t.reg 0 = s.reg 0 ∧ preserved s t := by
  let b := z.endAt high
  have path := sp.read (internal graph place (.inr (List.mem_flatMap.mpr
    ⟨_,m,by simp [SiteData.ids]⟩)) rd)
  have field : (siteRow z p q : Row) (if high then 3 else 2) = .ptr b.addr := by cases high <;> rfl
  have stored : b.stored x h := by
    obtain ⟨d,k⟩ : ∃ d, z ∈ x.archive d :=
      (List.mem_append.mp m).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp k
    obtain ⟨_,lo,up,_⟩ := (graph.resident d).rows i hi
    rw [e] at lo up
    cases high
    · exact lo
    exact up
  have idx : b.addr ∈ z.ids := by cases high <;> simp [b,SiteData.endAt,SiteData.ids]
  have br := sp.read (internal graph place (.inr (List.mem_flatMap.mpr ⟨_,m,idx⟩)) stored.2.1)
  let y := ((s.put 1 (.ptr b.addr)).put 2 (.scalar b.kind.code)).put 3 (.scalar 2)
  have tag : (boundRow b : Row) 0 = .scalar b.kind.code := rfl
  by_cases e : b.kind = .established
  · obtain ⟨l,lk,ma,mem⟩ := seed.present _ m high e
    obtain ⟨v,one⟩ := Option.isSome_iff_exists.mp ma
    obtain ⟨_,_,lr,_⟩ := stored.2.2 _ lk
    have row : b.line = some l := lk
    have id_ : l.addr ∈ z.ids := by
      cases high <;> simp [b,SiteData.endAt] at row <;> simp [SiteData.ids,row]
    have line := sp.read (internal graph place (.inr (List.mem_flatMap.mpr ⟨_,m,id_⟩)) lr)
    have ptr : (boundRow b : Row) 2 = .ptr l.addr := by simp [boundRow,row,optPtr]
    have val : (lineRow l : Row) 3 = optPtr (l.hitB.map Loc.cache) := rfl
    cases two : l.hitB with
    | none =>
      let u := (y.put 5 (.ptr l.addr)).put 6 .nil
      have ev : (side high).exec s = some u := by
        simp +decide [side,Step.seqList,Step.exec,Store.put,cur,path,field,br,tag,e,
          Kind.code,ptr,line,val,two,nil,optPtr,u,y]
      rw [push_skip (z:=z) (hi:=high) (by change ¬b.hits _;simp [BoundRec.hits,row,two])]
      exact ⟨u,g,(Step.sound _ _ ev).1.mono (by cases high <;> decide) le_rfl,sp,place,rfl,rfl,rfl,rfl⟩
    | some w =>
      let u := (y.put 5 (.ptr l.addr)).put 6 (.ptr w.cache)
      obtain ⟨t,k,run,out,done_,keep,save⟩ := insert_exec (s:=u) graph place sp cur rfl line
        (mem _ one) e row one two cap
      have ev : (side high).exec s = some t := by
        simp +decide [side,Step.seqList,Step.exec,Store.put,cur,path,field,br,tag,e,
          Kind.code,ptr,line,val,two,nil,optPtr]
        simp +decide [u,y,Store.put,e,Kind.code] at run
        rw [run]
      exact ⟨t,k,(Step.sound _ _ ev).1.mono (by cases high <;> decide) le_rfl,out,done_,keep,save⟩
  have ne : b.kind.code ≠ 2 := by cases k : b.kind <;> norm_num [Kind.code]; contradiction
  have ev : (side high).exec s = some y := by
    simp +decide [side,Step.seqList,Step.exec,Store.put,cur,path,field,br,tag,ne,y]
  rw [push_skip (z:=z) (hi:=high) (fun h => e h.1)]
  exact ⟨y,g,(Step.sound _ _ ev).1.mono (by cases high <;> decide) le_rfl,sp,place,rfl,rfl,rfl,rfl⟩

end DCH.Unified.Merger.DisjointCore.Hits
