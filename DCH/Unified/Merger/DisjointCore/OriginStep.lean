module
public import DCH.Unified.Merger.DisjointCore.ReplaceSlot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Origins
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

open Placement
def put (tab : IncidentTable) (s : SiteData) (high : Bool) :=
  let b := s.endAt high
  if b.kind = .established then
    extend tab b.vertex ((tab b.vertex).setOrigin high (some s.addr))
  else tab

def side (high : Bool) : Micro := .seqList [
  .read 0 (if high then 3 else 2) 1,.read 1 0 2,.const 2 3,
  .ifEq 2 3 (.seqList [.read 1 4 1,.read 1 6 1,.write 1 (if high then 4 else 5) 0]) .skip]

variable {z : SiteData} {p q : Word}

theorem side_runs (high : Bool) (graph : Graph x root h) (a : Placement h g x.all.toFinset tab)
    (sp : Split s.heap g f) (m : z ∈ x.both) (rd : h.lookup z.addr = some (siteRow z p q))
    (cur : s.reg 0 = .ptr z.addr) :
    ∃ t k, ((side high).toRoutine 8).Runs s t 12 s.size ∧ Split t.heap k f ∧
      Placement h k x.all.toFinset (put tab z high) ∧ t.reg 0 = s.reg 0 ∧ preserved s t := by
  let b := z.endAt high
  have path := sp.read (internal graph a (.inr (List.mem_flatMap.mpr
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
  have br := sp.read (internal graph a (.inr (List.mem_flatMap.mpr ⟨_,m,idx⟩)) stored.2.1)
  let y := ((s.put 1 (.ptr b.addr)).put 2 (.scalar b.kind.code)).put 3 (.scalar 2)
  by_cases e : b.kind = .established
  · let u := tab b.vertex
    let v := u.setOrigin high (some z.addr)
    have addr : v.addr = u.addr := by cases high <;> rfl
    have cell := a.indexed graph stored.1 (List.mem_toFinset.mpr stored.1)
    obtain ⟨r,lk,n,_⟩ := cell.loc
    let t : Mem := ⟨((y.put 1 (.ptr b.vertex.addr)).put 1 (.ptr u.addr)).reg,
      s.heap.insert u.addr (incidentRow v)⟩
    have eq : Function.update (incidentRow u) (if high then 4 else 5) (.ptr z.addr) =
        incidentRow v := by funext j;cases high <;> fin_cases j <;> rfl
    have ev : (side high).exec s = some t := by
      change r 6 = .ptr u.addr at n
      have get : s.heap.lookup u.addr = some (incidentRow u) := sp.read cell.record
      simp +decide [side,Step.seqList,Step.exec,Store.put,cur,path,field,br,
        show (boundRow b : Row) 0 = .scalar b.kind.code from rfl,
        show (boundRow b : Row) 4 = .ptr b.vertex.addr from rfl,e,Kind.code,sp.read lk,n,get,eq,t,y]
    have done_ := a.replace graph stored.1 (u:=v) addr
    rw [addr] at done_
    unfold put;dsimp only;rw [ite_eq_left e]
    exact ⟨t,_,(Step.sound _ _ ev).1,sp.insert (sp.sep _
      (Finmap.mem_of_lookup_eq_some cell.record)) (incidentRow v),done_,rfl,rfl,rfl,rfl⟩
  have ne : b.kind.code ≠ 2 := by cases k : b.kind <;> norm_num [Kind.code]; contradiction
  have ev : (side high).exec s = some y := by
    simp +decide [side,Step.seqList,Step.exec,Store.put,cur,path,field,br,
      show (boundRow b : Row) 0 = .scalar b.kind.code from rfl,ne,y]
  unfold put;dsimp only;rw [ite_eq_right e]
  exact ⟨y,g,(Step.sound _ _ ev).1,sp,a,rfl,rfl,rfl,rfl⟩

end DCH.Unified.Merger.DisjointCore.Origins
